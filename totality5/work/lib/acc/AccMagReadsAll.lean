/-
  lib/acc/AccMagReadsAll.lean — T46 shared library, P vs NP cell 5' (S5, GoodW, item (k') of work/PNP_MAG.md): the
  easy side of the k = 1 demand. An ACC0 formula that depends on each of the variables 0..l-1 has at least l leaves.
    occA, occL      variable i occurs in the formula (Boolean)
    upd, ev_nocc    changing a variable that does not occur does not change the value
    cntI, cnt_or, cnt_eq1, occ_le   #{i < l : i occurs} ≤ leaves
    reads_all       dependence on every variable below l ⇒ l ≤ leaves
  So the oracle bound demanded at k = 1 (size + leaves ≳ l·polylog l, AccMagReqFix) exceeds this easy bound by a
  polylog factor only.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagReqFix

namespace LibAccMagReadsAll
open Found.Pnp815

mutual
def occA (i : Nat) : AF → Bool
  | .var j => Nat.beq j i
  | .neg f => occA i f
  | .andG l => occL i l
  | .orG l => occL i l
  | .modG _ l => occL i l
def occL (i : Nat) : AFL → Bool
  | .nil => false
  | .cons f l => occA i f || occL i l
end

def upd (x : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool := fun j => cond (Nat.beq j i) b (x j)

mutual
theorem ev_nocc (x : Nat → Bool) (i : Nat) (b : Bool) : ∀ f : AF, occA i f = false → evA (upd x i b) f = evA x f
  | .var j, h => by show cond (Nat.beq j i) b (x j) = x j; rw [show Nat.beq j i = false from h]; rfl
  | .neg f, h => by show (!evA (upd x i b) f) = !evA x f; rw [ev_nocc x i b f h]
  | .andG l, h => (evL_nocc x i b l h).1
  | .orG l, h => (evL_nocc x i b l h).2.1
  | .modG m l, h => by
    show (match cntM (upd x i b) m l with | 0 => false | _ + 1 => true) = (match cntM x m l with | 0 => false | _ + 1 => true)
    rw [(evL_nocc x i b l h).2.2 m]
theorem evL_nocc (x : Nat → Bool) (i : Nat) (b : Bool) : ∀ l : AFL, occL i l = false →
    allA (upd x i b) l = allA x l ∧ anyA (upd x i b) l = anyA x l ∧ ∀ m, cntM (upd x i b) m l = cntM x m l
  | .nil, _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l, h => by
    have h1 : occA i f = false := by
      cases e : occA i f with
      | false => rfl
      | true => have h' : (occA i f || occL i l) = false := h; rw [e] at h'; exact h'
    have h2 : occL i l = false := by
      cases e : occL i l with
      | false => rfl
      | true => have h' : (occA i f || occL i l) = false := h; rw [e, Bool.or_true] at h'; exact h'
    have ih := evL_nocc x i b l h2
    have hf := ev_nocc x i b f h1
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evA (upd x i b) f && allA (upd x i b) l) = (evA x f && allA x l); rw [hf, ih.1]
    · show (evA (upd x i b) f || anyA (upd x i b) l) = (evA x f || anyA x l); rw [hf, ih.2.1]
    · show (match evA (upd x i b) f with | true => wrapM m (cntM (upd x i b) m l + 1) | false => cntM (upd x i b) m l) =
        (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l)
      rw [hf, ih.2.2 m]
end

/-- #{i < l : c i}. -/
def cntI (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | l + 1 => cntI c l + cond (c l) 1 0

theorem cnt_or (c d : Nat → Bool) : ∀ l, cntI (fun i => c i || d i) l ≤ cntI c l + cntI d l
  | 0 => Nat.le_refl 0
  | l + 1 => by
    show cntI (fun i => c i || d i) l + cond (c l || d l) 1 0 ≤ cntI c l + cond (c l) 1 0 + (cntI d l + cond (d l) 1 0)
    have ih := cnt_or c d l
    generalize cntI (fun i => c i || d i) l = u at ih
    generalize cntI c l = a at ih; generalize cntI d l = e at ih
    have e1 : a + cond (c l) 1 0 + (e + cond (d l) 1 0) = (a + e) + (cond (c l) 1 0 + cond (d l) 1 0) := by
      generalize cond (c l) 1 0 = p; generalize cond (d l) 1 0 = r; lib_nat
    rw [e1]
    refine Nat.add_le_add ih ?_
    cases c l with
    | true => cases d l with
      | true => exact Nat.le_succ 1
      | false => exact Nat.le_refl 1
    | false => cases d l with
      | true => exact Nat.le_refl 1
      | false => exact Nat.le_refl 0

theorem cnt_false : ∀ l, cntI (fun _ => false) l = 0
  | 0 => rfl
  | l + 1 => by show cntI (fun _ => false) l + 0 = 0; rw [cnt_false l]

theorem cnt_eq1 (j : Nat) : ∀ l, cntI (fun i => Nat.beq j i) l ≤ 1
  | 0 => Nat.zero_le 1
  | l + 1 => by
    show cntI (fun i => Nat.beq j i) l + cond (Nat.beq j l) 1 0 ≤ 1
    cases h : Nat.beq j l with
    | false => exact cnt_eq1 j l
    | true =>
      have hj : j = l := Nat.eq_of_beq_eq_true h
      have h0 : ∀ i, i < l → Nat.beq j i = false := fun i hi => by
        cases e : Nat.beq j i with
        | false => rfl
        | true => exact absurd (hj ▸ Nat.eq_of_beq_eq_true e ▸ hi) (Nat.lt_irrefl _)
      have hz : ∀ l', l' ≤ l → cntI (fun i => Nat.beq j i) l' = 0 := by
        intro l' hl'
        induction l' with
        | zero => rfl
        | succ l'' ih =>
          show cntI (fun i => Nat.beq j i) l'' + cond (Nat.beq j l'') 1 0 = 0
          rw [ih (Nat.le_trans (Nat.le_succ l'') hl'), h0 l'' hl']; rfl
      rw [hz l (Nat.le_refl l)]; exact Nat.le_refl 1

theorem cnt_congr (c d : Nat → Bool) (h : ∀ i, c i = d i) : ∀ l, cntI c l = cntI d l
  | 0 => rfl
  | l + 1 => by show cntI c l + cond (c l) 1 0 = cntI d l + cond (d l) 1 0; rw [cnt_congr c d h l, h l]

mutual
theorem occ_le (l : Nat) : ∀ f : AF, cntI (fun i => occA i f) l ≤ LibAccCompose.lvA f
  | .var j => cnt_eq1 j l
  | .neg f => occ_le l f
  | .andG ls => occL_le l ls
  | .orG ls => occL_le l ls
  | .modG _ ls => occL_le l ls
theorem occL_le (l : Nat) : ∀ ls : AFL, cntI (fun i => occL i ls) l ≤ LibAccCompose.lvL ls
  | .nil => Nat.le_of_eq (cnt_false l)
  | .cons f ls => Nat.le_trans (cnt_or (fun i => occA i f) (fun i => occL i ls) l)
      (Nat.add_le_add (occ_le l f) (occL_le l ls))
end

theorem cnt_all (c : Nat → Bool) : ∀ l, (∀ i, i < l → c i = true) → cntI c l = l
  | 0, _ => rfl
  | l + 1, h => by
    show cntI c l + cond (c l) 1 0 = l + 1
    rw [cnt_all c l (fun i hi => h i (Nat.le_trans hi (Nat.le_succ l))), h l (Nat.lt_succ_self l)]; rfl

/-- **A formula depending on every variable below l has at least l leaves.** -/
theorem reads_all (f : AF) (l : Nat) (hd : ∀ i, i < l → ∃ x b, evA (upd x i b) f ≠ evA x f) :
    l ≤ LibAccCompose.lvA f := by
  have hocc : ∀ i, i < l → occA i f = true := fun i hi => by
    cases e : occA i f with
    | true => rfl
    | false => match hd i hi with
      | ⟨x, b, hne⟩ => exact absurd (ev_nocc x i b f e) hne
  rw [← cnt_all (fun i => occA i f) l hocc]
  exact occ_le l f

end LibAccMagReadsAll

#print axioms LibAccMagReadsAll.ev_nocc
#print axioms LibAccMagReadsAll.evL_nocc
#print axioms LibAccMagReadsAll.cnt_or
#print axioms LibAccMagReadsAll.cnt_false
#print axioms LibAccMagReadsAll.cnt_eq1
#print axioms LibAccMagReadsAll.cnt_congr
#print axioms LibAccMagReadsAll.occ_le
#print axioms LibAccMagReadsAll.occL_le
#print axioms LibAccMagReadsAll.cnt_all
#print axioms LibAccMagReadsAll.reads_all
