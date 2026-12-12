/-
  stmt/clay/PowSU2 — T45C-b3 structure side: powers of an element X of the Lie algebra of SU(2).
  With a = Im x_00, b = Re x_01, c = Im x_01 and delta = a^2 + b^2 + c^2 (skew-Hermitian, trace 0):
      X^2 = -delta I   (sq_re, sq_im),
      X^n = p_n I + q_n X  with  p_{n+1} = -delta q_n, q_{n+1} = p_n  (pow_form).
  Lean 4 core only, no axioms.
-/
import stmt.clay.TanSU2

namespace Open.YangMillsC.PowSU2

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.TanSU2 LibRing

/-- the entries of X in the Lie algebra of SU(2), from skew-Hermitian and trace 0 -/
structure Ent (X : LM) : Prop where
  r00 : (X 0 0).1 = ratR.zero
  r11 : (X 1 1).1 = ratR.zero
  r10 : (X 1 0).1 = ratR.neg (X 0 1).1
  i10 : (X 1 0).2 = (X 0 1).2
  i11 : (X 1 1).2 = ratR.neg (X 0 0).2

theorem ent_of (X : LM) (hs : SkewH 2 X) (ht : ratR.add (X 0 0).2 (X 1 1).2 = ratR.zero) : Ent X where
  r00 := zero_of_neg _ (hs 0 0 l0 l0).1
  r11 := zero_of_neg _ (hs 1 1 l1 l1).1
  r10 := (hs 0 1 l0 l1).1
  i10 := (hs 0 1 l0 l1).2
  i11 := by
    calc (X 1 1).2 = ratR.add (ratR.add (X 0 0).2 (X 1 1).2) (ratR.neg (X 0 0).2) := by lib_ring
      _ = ratR.add ratR.zero (ratR.neg (X 0 0).2) := by rw [ht]
      _ = ratR.neg (X 0 0).2 := by lib_ring

/-- delta = det X = a^2 + b^2 + c^2 -/
def dl (X : LM) : Q :=
  ratR.add (ratR.mul (X 0 0).2 (X 0 0).2) (ratR.add (ratR.mul (X 0 1).1 (X 0 1).1) (ratR.mul (X 0 1).2 (X 0 1).2))

/-- the scalars of X^n = p_n I + q_n X -/
def pq (X : LM) : Nat → Q × Q
  | 0 => (ratR.one, ratR.zero)
  | n + 1 => (ratR.neg (ratR.mul (dl X) (pq X n).2), (pq X n).1)

/-- the entries of a matrix M with M = p I + q X, in the rows used by lmMul -/
def IsPQ (X M : LM) (p q : Q) : Prop :=
  ∀ i j, i < 2 → j < 2 → (M i j).1 = ratR.add (ratR.mul p (ci i j)) (ratR.mul q (X i j).1) ∧
    (M i j).2 = ratR.mul q (X i j).2

theorem lt2 (i : Nat) (h : i < 2) : i = 0 ∨ i = 1 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
    cases i with
    | zero => exact Or.inr rfl
    | succ i => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero i)

theorem ci00 : ci 0 0 = ratR.one := rfl
theorem ci01 : ci 0 1 = ratR.zero := rfl
theorem ci10 : ci 1 0 = ratR.zero := rfl
theorem ci11 : ci 1 1 = ratR.one := rfl

/-- one step: (p I + q X) X = (-delta q) I + p X, entry (i, j) -/
theorem step (X M : LM) (p q : Q) (e : Ent X) (h : IsPQ X M p q) :
    IsPQ X (lmMul 2 M X) (ratR.neg (ratR.mul (dl X) q)) p := by
  intro i j hi hj
  have h0 := h i 0 hi l0
  have h1 := h i 1 hi l1
  have r : (lmMul 2 M X i j).1 = ratR.add (ratR.add ratR.zero
      (ratR.add (ratR.mul (M i 0).1 (X 0 j).1) (ratR.neg (ratR.mul (M i 0).2 (X 0 j).2))))
      (ratR.add (ratR.mul (M i 1).1 (X 1 j).1) (ratR.neg (ratR.mul (M i 1).2 (X 1 j).2))) := rfl
  have s : (lmMul 2 M X i j).2 = ratR.add (ratR.add ratR.zero
      (ratR.add (ratR.mul (M i 0).1 (X 0 j).2) (ratR.mul (M i 0).2 (X 0 j).1)))
      (ratR.add (ratR.mul (M i 1).1 (X 1 j).2) (ratR.mul (M i 1).2 (X 1 j).1)) := rfl
  rw [r, s, h0.1, h0.2, h1.1, h1.2]
  unfold dl
  cases lt2 i hi with
  | inl hi0 =>
    subst hi0
    cases lt2 j hj with
    | inl hj0 =>
      subst hj0
      try rw [ci00]
      try rw [ci01]
      try rw [ci10]
      try rw [ci11]
      show ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul p ratR.one) (ratR.mul q (X 0 0).1)) (X 0 0).1)
          (ratR.neg (ratR.mul (ratR.mul q (X 0 0).2) (X 0 0).2))))
          (ratR.add (ratR.mul (ratR.add (ratR.mul p ratR.zero) (ratR.mul q (X 0 1).1)) (X 1 0).1)
          (ratR.neg (ratR.mul (ratR.mul q (X 0 1).2) (X 1 0).2))) =
        ratR.add (ratR.mul (ratR.neg (ratR.mul _ q)) ratR.one) (ratR.mul p (X 0 0).1) ∧ _
      rw [e.r00, e.r10, e.i10]
      exact ⟨by lib_ring, by show _ = ratR.mul p (X 0 0).2; lib_ring⟩
    | inr hj1 =>
      subst hj1
      try rw [ci00]
      try rw [ci01]
      try rw [ci10]
      try rw [ci11]
      show ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul p ratR.one) (ratR.mul q (X 0 0).1)) (X 0 1).1)
          (ratR.neg (ratR.mul (ratR.mul q (X 0 0).2) (X 0 1).2))))
          (ratR.add (ratR.mul (ratR.add (ratR.mul p ratR.zero) (ratR.mul q (X 0 1).1)) (X 1 1).1)
          (ratR.neg (ratR.mul (ratR.mul q (X 0 1).2) (X 1 1).2))) =
        ratR.add (ratR.mul (ratR.neg (ratR.mul _ q)) ratR.zero) (ratR.mul p (X 0 1).1) ∧ _
      rw [e.r00, e.r11, e.i11]
      exact ⟨by lib_ring, by show _ = ratR.mul p (X 0 1).2; lib_ring⟩
  | inr hi1 =>
    subst hi1
    cases lt2 j hj with
    | inl hj0 =>
      subst hj0
      try rw [ci00]
      try rw [ci01]
      try rw [ci10]
      try rw [ci11]
      show ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul p ratR.zero) (ratR.mul q (X 1 0).1)) (X 0 0).1)
          (ratR.neg (ratR.mul (ratR.mul q (X 1 0).2) (X 0 0).2))))
          (ratR.add (ratR.mul (ratR.add (ratR.mul p ratR.one) (ratR.mul q (X 1 1).1)) (X 1 0).1)
          (ratR.neg (ratR.mul (ratR.mul q (X 1 1).2) (X 1 0).2))) =
        ratR.add (ratR.mul (ratR.neg (ratR.mul _ q)) ratR.zero) (ratR.mul p (X 1 0).1) ∧ _
      rw [e.r00, e.r11, e.r10, e.i10, e.i11]
      exact ⟨by lib_ring, by show _ = ratR.mul p (X 0 1).2; lib_ring⟩
    | inr hj1 =>
      subst hj1
      try rw [ci00]
      try rw [ci01]
      try rw [ci10]
      try rw [ci11]
      show ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul p ratR.zero) (ratR.mul q (X 1 0).1)) (X 0 1).1)
          (ratR.neg (ratR.mul (ratR.mul q (X 1 0).2) (X 0 1).2))))
          (ratR.add (ratR.mul (ratR.add (ratR.mul p ratR.one) (ratR.mul q (X 1 1).1)) (X 1 1).1)
          (ratR.neg (ratR.mul (ratR.mul q (X 1 1).2) (X 1 1).2))) =
        ratR.add (ratR.mul (ratR.neg (ratR.mul _ q)) ratR.one) (ratR.mul p (X 1 1).1) ∧ _
      rw [e.r11, e.r10, e.i10, e.i11]
      exact ⟨by lib_ring, by show _ = ratR.mul p (ratR.neg (X 0 0).2); lib_ring⟩

theorem pq_zero (X : LM) : IsPQ X (lmPow 2 X 0) ratR.one ratR.zero := by
  intro i j _ _
  exact ⟨by show ci i j = _; lib_ring, by show ratR.zero = _; lib_ring⟩

/-- **powers**: X^n = p_n I + q_n X for X in the Lie algebra of SU(2) -/
theorem pow_form (X : LM) (e : Ent X) : ∀ n, IsPQ X (lmPow 2 X n) (pq X n).1 (pq X n).2
  | 0 => pq_zero X
  | n + 1 => step X (lmPow 2 X n) _ _ e (pow_form X e n)

end Open.YangMillsC.PowSU2

#print axioms Open.YangMillsC.PowSU2.ent_of
#print axioms Open.YangMillsC.PowSU2.lt2
#print axioms Open.YangMillsC.PowSU2.ci00
#print axioms Open.YangMillsC.PowSU2.step
#print axioms Open.YangMillsC.PowSU2.pq_zero
#print axioms Open.YangMillsC.PowSU2.pow_form
