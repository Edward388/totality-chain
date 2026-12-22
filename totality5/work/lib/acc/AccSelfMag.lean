/-
  lib/acc/AccSelfMag.lean — T46 shared library, P vs NP cell 5' (round 5, R5c of work/PNP_MAG.md): projections cannot
  shrink a sensitive language, so self-reductions of Sigma_3-SAT by projections only go up in length (wall W9).
    lit_dep     a literal or constant (AccNechProj.IsLit) depends on at most one variable, litVar
    no_shrink   if F = G ∘ σ with σ a projection, G reading only its first l' variables, and F sensitive to each of its
                first l variables (flipping bit i changes F somewhere), then l ≤ l'
    (remark)    so a projection from length l into length N = l' carries a size bound N^k for the target down to the
                source only as l^(c·k) when N ≤ l^c with c ≥ 1: the excluded exponent never grows (statement in
                work/PNP_MAG.md; this file proves the length part)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Exp

namespace LibAccSelfMag
open Found.Pnp815 LibAccNechAF LibAccNechCount LibAccNechED LibAccNechProj LibAccCoEdCnf

def litV2 : AF → Nat
  | .var j => j
  | .neg _ => 0
  | .andG _ => 0
  | .orG _ => 0
  | .modG _ _ => 0

def litVar : AF → Nat
  | .var j => j
  | .neg f => litV2 f
  | .andG _ => 0
  | .orG _ => 0
  | .modG _ _ => 0

theorem lit_dep (f : AF) (h : IsLit f) (x x' : Nat → Bool) (e : x (litVar f) = x' (litVar f)) :
    evA x f = evA x' f := by
  match h with
  | .inl ⟨j, ej⟩ => rw [ej] at e ⊢; exact e
  | .inr (.inl ⟨j, ej⟩) => rw [ej] at e ⊢; have e' : x j = x' j := e; show (!x j) = (!x' j); rw [e']
  | .inr (.inr (.inl ej)) => rw [ej]; rfl
  | .inr (.inr (.inr ej)) => rw [ej]; rfl

def flip (x : Nat → Bool) (i : Nat) : Nat → Bool := fun j => cond (Nat.beq j i) (!x j) (x j)

theorem flip_ne (x : Nat → Bool) (i j : Nat) (h : j ≠ i) : flip x i j = x j := by
  show cond (Nat.beq j i) (!x j) (x j) = x j
  rw [LibAccNechED.beq_ne h]; rfl

def memN (a : Nat) : List Nat → Bool
  | [] => false
  | b :: l => Nat.beq a b || memN a l

theorem memN_false (a : Nat) : ∀ l : List Nat, memN a l = false → ∀ b, LibAccMcsp.Mem b l → b ≠ a
  | [], _, _, h => nomatch h
  | b :: l, h, c, hc => by
    have h' : (Nat.beq a b || memN a l) = false := h
    cases hb : Nat.beq a b with
    | true => rw [hb] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hb] at h'
      match hc with
      | Or.inl e => rw [e]; exact fun e2 => by rw [e2, LibMod.beq_self] at hb; exact Bool.noConfusion hb
      | Or.inr hc' => exact memN_false a l h' c hc'

theorem memN_true (a : Nat) : ∀ l : List Nat, memN a l = true → LibAccMcsp.Mem a l
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    have h' : (Nat.beq a b || memN a l) = true := h
    cases hb : Nat.beq a b with
    | true => exact Or.inl (Nat.eq_of_beq_eq_true hb)
    | false => rw [hb] at h'; exact Or.inr (memN_true a l h')

def eraseOne (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: l => cond (Nat.beq b a) l (b :: eraseOne a l)
theorem mem_erase_ne (a i : Nat) : ∀ vs : List Nat, i ≠ a → LibAccMcsp.Mem i vs → LibAccMcsp.Mem i (eraseOne a vs)
  | [], _, h => nomatch h
  | b :: l, hne, h => by
    show LibAccMcsp.Mem i (cond (Nat.beq b a) l (b :: eraseOne a l))
    cases hb : Nat.beq b a with
    | true =>
      have eb := Nat.eq_of_beq_eq_true hb
      match h with
      | Or.inl e => exact absurd (e.trans eb) hne
      | Or.inr h' => exact h'
    | false =>
      match h with
      | Or.inl e => exact Or.inl e
      | Or.inr h' => exact Or.inr (mem_erase_ne a i l hne h')
theorem len_erase (a : Nat) : ∀ vs : List Nat, LibAccMcsp.Mem a vs → (eraseOne a vs).length + 1 = vs.length
  | [], h => nomatch h
  | b :: l, h => by
    show (cond (Nat.beq b a) l (b :: eraseOne a l)).length + 1 = l.length + 1
    cases hb : Nat.beq b a with
    | true => rfl
    | false =>
      match h with
      | Or.inl e => rw [e, LibMod.beq_self] at hb; exact Bool.noConfusion hb
      | Or.inr h' => show (eraseOne a l).length + 1 + 1 = l.length + 1; rw [len_erase a l h']


/-- count of distinct targets: if all of 0..l-1 occur in vs then l ≤ |vs|. -/
theorem cover_le : ∀ (l : Nat) (vs : List Nat), (∀ i, i < l → LibAccMcsp.Mem i vs) → l ≤ vs.length
  | 0, _, _ => Nat.zero_le _
  | l + 1, vs, h => by
    have hm := h l (Nat.lt_succ_self l)
    have h2 : ∀ i, i < l → LibAccMcsp.Mem i (eraseOne l vs) := fun i hi =>
      mem_erase_ne l i vs (fun e => Nat.lt_irrefl l (e ▸ hi)) (h i (Nat.lt_succ_of_lt hi))
    have ih := cover_le l (eraseOne l vs) h2
    rw [← len_erase l vs hm]
    exact Nat.succ_le_succ ih

/-- **No shrinking projection.** -/
theorem no_shrink (l l' : Nat) (σ : Nat → AF) (hσ : ∀ i, IsLit (σ i)) (G : (Nat → Bool) → Bool)
    (hG : ∀ y y', (∀ p, p < l' → y p = y' p) → G y = G y') (F : (Nat → Bool) → Bool)
    (hF : ∀ x, F x = G (fun i => evA x (σ i))) (hs : ∀ i, i < l → ∃ x, F x ≠ F (flip x i)) : l ≤ l' := by
  let vs := LibAccMcsp.mapB (fun p => litVar (σ p)) (rng l')
  have hc : ∀ i, i < l → LibAccMcsp.Mem i vs := fun i hi => by
    cases hm : memN i vs with
    | true => exact memN_true i vs hm
    | false =>
      match hs i hi with
      | ⟨x, hx⟩ =>
        apply absurd _ hx
        rw [hF, hF]
        apply hG
        intro p hp
        apply lit_dep (σ p) (hσ p)
        have hne : litVar (σ p) ≠ i :=
          memN_false i vs hm _ (LibAccMcsp.mem_map (fun p => litVar (σ p)) p _ (mem_rngM l' p hp))
        exact (flip_ne x i _ hne).symm
  have h := cover_le l vs hc
  rw [len_map, len_rng] at h
  exact h

end LibAccSelfMag

#print axioms LibAccSelfMag.lit_dep
#print axioms LibAccSelfMag.flip_ne
#print axioms LibAccSelfMag.memN_false
#print axioms LibAccSelfMag.memN_true
#print axioms LibAccSelfMag.mem_erase_ne
#print axioms LibAccSelfMag.len_erase
#print axioms LibAccSelfMag.cover_le
#print axioms LibAccSelfMag.no_shrink
