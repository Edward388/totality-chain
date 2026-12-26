/-
  lib/acc/AccIndepGreedy.lean — T46 shared library, P vs NP cell 5' (round 1252, greedy independent positions).
  greedy G k l picks positions of l pairwise read by no common gate of G (pw_greedy: PW G of the result).
  len_greedy: if every position of l conflicts (equal, or shares a gate of G) with at most K positions of l, then
  l.length <= (K + 1) * (greedy G k l).length. Used to turn the eleven-input bounds (typeL_circ) into pair counts.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIndep6Circ
namespace LibAccIndepGreedy
open LibAccSqAdd (wAt noPair)
open LibAccIndep6Circ (Hd PW)

/-- Gate weights ws read position p. -/
def rd (ws : List Nat) (p : Nat) : Bool := !(Nat.beq (wAt ws p) 0)

/-- Some gate of G reads both p and q. -/
def shareB : List (List Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (ws, _) :: G, p, q => (rd ws p && rd ws q) || shareB G p q

/-- Conflict: q = p or q shares a gate with p. -/
def cf (G : List (List Nat × Nat)) (p q : Nat) : Bool := Nat.beq q p || shareB G p q

def cnt (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | q :: l => cond (f q) (cnt f l + 1) (cnt f l)

def filt (f : Nat → Bool) : List Nat → List Nat
  | [] => []
  | q :: l => cond (f q) (q :: filt f l) (filt f l)

def AllP (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | q :: l => P q ∧ AllP P l

/-- Number of gates of G reading p. -/
def deg : List (List Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (ws, _) :: G, p => cond (rd ws p) (deg G p + 1) (deg G p)

/-- Wires of G into the positions of l (sum of degrees). -/
def sumDeg (G : List (List Nat × Nat)) : List Nat → Nat
  | [] => 0
  | q :: l => deg G q + sumDeg G l

/-- Every gate of G reads at most D positions of l. -/
def FanL (D : Nat) (l : List Nat) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: G => cnt (rd ws) l ≤ D ∧ FanL D l G

/-- Greedy independent set with fuel. -/
def greedy (G : List (List Nat × Nat)) : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, p :: l => p :: greedy G k (filt (fun q => !cf G p q) l)

theorem beq_false_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := fun e => by
  rw [e, LibMod.beq_self] at h; exact Bool.noConfusion h

theorem rd_false {ws : List Nat} {p : Nat} (h : rd ws p = false) : wAt ws p = 0 := by
  unfold rd at h
  cases hb : Nat.beq (wAt ws p) 0
  · rw [hb] at h; exact Bool.noConfusion h
  · exact LibMod.beq_true hb

theorem or_false_l {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

theorem and_false_c {a b : Bool} (h : (a && b) = false) : a = false ∨ b = false := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr h

theorem noPair_of : ∀ (G : List (List Nat × Nat)) (p q : Nat), shareB G p q = false → noPair p q G
  | [], _, _, _ => trivial
  | (ws, _) :: G, p, q, h => by
    have h2 := or_false_l h
    refine ⟨?_, noPair_of G p q h2.2⟩
    cases and_false_c h2.1 with
    | inl a => exact Or.inl (rd_false a)
    | inr b => exact Or.inr (rd_false b)

theorem shareB_comm : ∀ (G : List (List Nat × Nat)) (p q : Nat), shareB G p q = shareB G q p
  | [], _, _ => rfl
  | (ws, _) :: G, p, q => by
    show ((rd ws p && rd ws q) || shareB G p q) = ((rd ws q && rd ws p) || shareB G q p)
    rw [shareB_comm G p q]; cases rd ws p <;> cases rd ws q <;> rfl

theorem allP_filt {P : Nat → Prop} (f : Nat → Bool) : ∀ l : List Nat, AllP P l → AllP P (filt f l)
  | [], _ => trivial
  | q :: l, h => by
    unfold filt
    cases f q
    · exact allP_filt f l h.2
    · exact ⟨h.1, allP_filt f l h.2⟩

theorem allP_filt_f (f : Nat → Bool) : ∀ l : List Nat, AllP (fun q => f q = true) (filt f l)
  | [] => trivial
  | q :: l => by
    unfold filt
    cases hq : f q
    · exact allP_filt_f f l
    · exact ⟨hq, allP_filt_f f l⟩

theorem allP_mono {P Q : Nat → Prop} (hPQ : ∀ q, P q → Q q) : ∀ l : List Nat, AllP P l → AllP Q l
  | [], _ => trivial
  | q :: l, h => ⟨hPQ q h.1, allP_mono hPQ l h.2⟩

theorem allP_and {P Q : Nat → Prop} : ∀ l : List Nat, AllP P l → AllP Q l → AllP (fun q => P q ∧ Q q) l
  | [], _, _ => trivial
  | _ :: l, h1, h2 => ⟨⟨h1.1, h2.1⟩, allP_and l h1.2 h2.2⟩

theorem allP_greedy {P : Nat → Prop} (G : List (List Nat × Nat)) : ∀ (k : Nat) (l : List Nat), AllP P l →
    AllP P (greedy G k l)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | k + 1, _ :: l, h => ⟨h.1, allP_greedy G k _ (allP_filt _ l h.2)⟩

theorem hd_of (G : List (List Nat × Nat)) (p : Nat) : ∀ l : List Nat, AllP (fun q => (!cf G p q) = true) l → Hd G p l
  | [], _ => trivial
  | q :: l, h => by
    have e : cf G p q = false := by
      have h1 : (!cf G p q) = true := h.1
      cases hc : cf G p q
      · rfl
      · rw [hc] at h1; exact Bool.noConfusion h1
    have e2 := or_false_l e
    refine ⟨⟨fun hpq => beq_false_ne e2.1 hpq.symm, noPair_of G p q e2.2, noPair_of G q p ?_⟩, hd_of G p l h.2⟩
    rw [shareB_comm]; exact e2.2

theorem pw_greedy (G : List (List Nat × Nat)) : ∀ (k : Nat) (l : List Nat), PW G (greedy G k l)
  | 0, _ => trivial
  | _ + 1, [] => trivial
  | k + 1, p :: l => ⟨hd_of G p _ (allP_greedy G k _ (allP_filt_f _ l)), pw_greedy G k _⟩

theorem cnt_filt_le (f g : Nat → Bool) : ∀ l : List Nat, cnt f (filt g l) ≤ cnt f l
  | [] => Nat.le_refl 0
  | q :: l => by
    unfold filt
    cases g q <;> cases hf : f q
    · show cnt f (filt g l) ≤ cond (f q) (cnt f l + 1) (cnt f l); rw [hf]; exact cnt_filt_le f g l
    · show cnt f (filt g l) ≤ cond (f q) (cnt f l + 1) (cnt f l); rw [hf]
      exact Nat.le_succ_of_le (cnt_filt_le f g l)
    · show cond (f q) (cnt f (filt g l) + 1) (cnt f (filt g l)) ≤ cond (f q) (cnt f l + 1) (cnt f l); rw [hf]
      exact cnt_filt_le f g l
    · show cond (f q) (cnt f (filt g l) + 1) (cnt f (filt g l)) ≤ cond (f q) (cnt f l + 1) (cnt f l); rw [hf]
      exact Nat.succ_le_succ (cnt_filt_le f g l)

theorem len_filt (f : Nat → Bool) : ∀ l : List Nat, (filt (fun q => !f q) l).length + cnt f l = l.length
  | [] => rfl
  | q :: l => by
    have ih := len_filt f l
    unfold filt
    cases hq : f q
    · show (q :: filt (fun q => !f q) l).length + cond (f q) (cnt f l + 1) (cnt f l) = l.length + 1
      rw [hq]; show (filt (fun q => !f q) l).length + 1 + cnt f l = l.length + 1
      rw [← ih]; lib_nat
    · show (filt (fun q => !f q) l).length + cond (f q) (cnt f l + 1) (cnt f l) = l.length + 1
      rw [hq]; show (filt (fun q => !f q) l).length + (cnt f l + 1) = l.length + 1
      rw [← ih]; lib_nat

/-- Greedy picks at least a (K+1)-th of a list in which every element conflicts with at most K elements. -/
theorem len_greedy (G : List (List Nat × Nat)) (K : Nat) : ∀ (k : Nat) (l : List Nat), l.length ≤ k →
    AllP (fun p => cnt (cf G p) l ≤ K) l → l.length ≤ (K + 1) * (greedy G k l).length
  | 0, [], _, _ => Nat.zero_le _
  | 0, _ :: _, hk, _ => absurd hk (Nat.not_succ_le_zero _)
  | _ + 1, [], _, _ => Nat.zero_le _
  | k + 1, p :: l, hk, h => by
    have hpp : cf G p p = true := by unfold cf; rw [LibMod.beq_self]; rfl
    have h1 : cnt (cf G p) (p :: l) = cnt (cf G p) l + 1 := by show cond (cf G p p) _ _ = _; rw [hpp]; rfl
    have hc : cnt (cf G p) l + 1 ≤ K := h1 ▸ h.1
    have lf := len_filt (cf G p) l
    have hk' : (filt (fun q => !cf G p q) l).length ≤ k :=
      Nat.le_trans (Nat.le.intro lf) (Nat.le_of_succ_le_succ hk)
    have hb : AllP (fun q => cnt (cf G q) (filt (fun q => !cf G p q) l) ≤ K) (filt (fun q => !cf G p q) l) :=
      allP_filt _ l (allP_mono (fun q hq => Nat.le_trans (cnt_filt_le _ _ l)
        (Nat.le_trans (show cnt (cf G q) l ≤ cnt (cf G q) (p :: l) by
          show cnt (cf G q) l ≤ cond (cf G q p) _ _; cases cf G q p
          · exact Nat.le_refl _
          · exact Nat.le_succ _) hq)) l h.2)
    have ih := len_greedy G K k _ hk' hb
    show l.length + 1 ≤ (K + 1) * ((greedy G k (filt (fun q => !cf G p q) l)).length + 1)
    rw [← lf]
    generalize (filt (fun q => !cf G p q) l).length = a at *
    generalize (greedy G k (filt (fun q => !cf G p q) l)).length = b at *
    generalize cnt (cf G p) l = c at *
    have : a + c + 1 ≤ (K + 1) * b + K := by
      have := Nat.add_le_add ih hc
      exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) this
    exact Nat.le_trans this (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (by lib_nat)))

end LibAccIndepGreedy

#print axioms LibAccIndepGreedy.beq_false_ne
#print axioms LibAccIndepGreedy.rd_false
#print axioms LibAccIndepGreedy.or_false_l
#print axioms LibAccIndepGreedy.and_false_c
#print axioms LibAccIndepGreedy.noPair_of
#print axioms LibAccIndepGreedy.shareB_comm
#print axioms LibAccIndepGreedy.allP_filt
#print axioms LibAccIndepGreedy.allP_filt_f
#print axioms LibAccIndepGreedy.allP_mono
#print axioms LibAccIndepGreedy.allP_and
#print axioms LibAccIndepGreedy.allP_greedy
#print axioms LibAccIndepGreedy.hd_of
#print axioms LibAccIndepGreedy.pw_greedy
#print axioms LibAccIndepGreedy.cnt_filt_le
#print axioms LibAccIndepGreedy.len_filt
#print axioms LibAccIndepGreedy.len_greedy
