/-
  hodge/LoPair.lean — HODGE goal HC-T1c-f2c (xii) (lower/lower injectivity for two points of the lower simplices):
  for points q, q' of the plane with |q|_1 = m, |q'|_1 = m' in [0, 1] whose lower lines loL q m, loL q' m' are
  within angle f, |q - q'|_1^2 <= 68 f. Puts together the polar form (hodge/LoPolar, with the case q = 0 by hand),
  the line in polar form (hodge/LoHalf.lo_form), the bounds D >= 1/2 (hodge/LoHalf.d_half) and |z|^2 <= 8
  (hodge/LoBound.z_le8), and hodge/LoGlue.lo_glue or hodge/LoSym.lo_glue' after ordering m, m' (rat_total).
    q_dec         x = 0 or x is not 0 (by the numerator)
    sum_zero      a, b >= 0, a + b = 0 gives a = 0
    abs_zero_eq   |x| = 0 gives x = 0
    polar_any     |q|_1 = m gives q = m v with |v|_1 = 1 (v = (1, 0) when q = 0)
    abs_swap      |x - y| = |y - x|
    lo_pair       the statement
  Lean 4 core plus hodge/LoSym, hodge/LoBound, hodge/LoHalf. Proofs by hand.
-/
import hodge.LoSym
import hodge.LoBound
import hodge.LoHalf

namespace LoPair
open Open.HodgeF LibRat Open.RQ P1OctBox P1OctMap LibRing AngleW QAbs LoClamp LoGlue

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **x = 0 or x is not 0.** -/
theorem q_dec (x : Q) : x = ratR.zero ∨ x ≠ zeroQ := by
  cases h : x.num with
  | ofNat k =>
    cases k with
    | zero => exact Or.inl (zero_eq x h)
    | succ k => exact Or.inr (ne_zero_num x k h)
  | negSucc k =>
    refine Or.inr (fun h0 => ?_)
    have h' := congrArg Q.num h0
    rw [h] at h'
    have e0 : (zeroQ).num = 0 := rfl
    rw [e0] at h'
    exact Int.noConfusion h'

theorem sum_zero (a b : Q) (ha : ratPos.nn a) (hb : ratPos.nn b) (h0 : A a b = ratR.zero) : a = ratR.zero := by
  have e : N a = b :=
    calc N a = A b (N (A a b)) := by lib_ring
      _ = A b (N ratR.zero) := by rw [h0]
      _ = b := by lib_ring
  have hn : ratPos.nn (N a) := by
    rw [e]
    exact hb
  exact rat_antisymm a ha hn

theorem abs_zero_eq (x : Q) (h : absQ x = ratR.zero) : x = ratR.zero := by
  cases abs_cases x with
  | inl p => exact p.1.symm.trans h
  | inr p =>
    calc x = N (N x) := by lib_ring
      _ = N (absQ x) := by rw [p.1]
      _ = N ratR.zero := by rw [h]
      _ = ratR.zero := by lib_ring

/-- **Polar form with the zero case**: |q|_1 = m gives v with |v|_1 = 1 and q = m v. -/
theorem polar_any (q1 q2 m : Q) (hq : A (absQ q1) (absQ q2) = m) :
    ∃ v1 v2 : Q, A (absQ v1) (absQ v2) = ratR.one ∧ M m v1 = q1 ∧ M m v2 = q2 := by
  cases q_dec (A (absQ q1) (absQ q2)) with
  | inr hz =>
    obtain ⟨a, b, c⟩ := LoPolar.polar q1 q2 hz
    rw [← hq]
    exact ⟨_, _, a, b, c⟩
  | inl h0 =>
    have z1 : q1 = ratR.zero := abs_zero_eq q1 (sum_zero _ _ (abs_nn q1) (abs_nn q2) h0)
    have h0' : A (absQ q2) (absQ q1) = ratR.zero := by
      have e : A (absQ q2) (absQ q1) = A (absQ q1) (absQ q2) := by lib_ring
      rw [e]
      exact h0
    have z2 : q2 = ratR.zero := abs_zero_eq q2 (sum_zero _ _ (abs_nn q2) (abs_nn q1) h0')
    refine ⟨ratR.one, ratR.zero, ?_, ?_, ?_⟩
    · rw [LoPolar.abs_of_nn ratR.one ⟨1, rfl⟩, LoPolar.abs_of_nn ratR.zero ⟨0, rfl⟩]
      lib_ring
    · rw [← hq, h0, z1]
      lib_ring
    · rw [← hq, h0, z2]
      lib_ring

/-- **|x - y| = |y - x|.** -/
theorem abs_swap (x y : Q) : absQ (A x (N y)) = absQ (A y (N x)) := by
  have e : A x (N y) = N (A y (N x)) := by lib_ring
  rw [e, LoSym.abs_neg]

/-- **Lower/lower injectivity**: |q|_1 = m, |q'|_1 = m' in [0, 1] and the lower lines within angle f give
|q - q'|_1^2 <= 68 f. -/
theorem lo_pair (q q' : GQ) (m m' f : Q) (hf : ratPos.nn f)
    (hm : ratPos.nn m) (hm1 : ratPos.nn (A ratR.one (N m))) (hm' : ratPos.nn m') (hm1' : ratPos.nn (A ratR.one (N m')))
    (hq : A (absQ q.1) (absQ q.2) = m) (hq' : A (absQ q'.1) (absQ q'.2) = m')
    (h : AngleLeN (loL q m) (loL q' m') f) :
    ratPos.nn (A (M (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2)) f) (N (M (A (absQ (A q.1 (N q'.1))) (absQ (A q.2 (N q'.2))))
      (A (absQ (A q.1 (N q'.1))) (absQ (A q.2 (N q'.2))))))) := by
  obtain ⟨v1, v2, hv, e1, e2⟩ := polar_any q.1 q.2 m hq
  obtain ⟨w1, w2, hw, e1', e2'⟩ := polar_any q'.1 q'.2 m' hq'
  have eq : q = (M m v1, M m v2) := by rw [e1, e2]
  have eq' : q' = (M m' w1, M m' w2) := by rw [e1', e2']
  rw [eq, eq'] at h
  rw [eq, eq']
  rw [LoHalf.lo_form m v1 v2, LoHalf.lo_form m' w1 w2] at h
  have hD := LoHalf.d_half m v1 v2 (A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m)) hv rfl
  have hD' := LoHalf.d_half m' w1 w2 (A (A (M (M m' m') (A (M w1 w1) (M w2 w2))) ratR.one) (N m')) hw rfl
  have hz := LoBound.z_le8 m v1 v2 (A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m)) hm hm1 hv rfl
  have hz' := LoBound.z_le8 m' w1 w2 (A (A (M (M m' m') (A (M w1 w1) (M w2 w2))) ratR.one) (N m')) hm' hm1' hw rfl
  cases rat_total (A m (N m')) with
  | inl hmm =>
    exact lo_glue m m' v1 v2 w1 w2 (A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m)) (A (A (M (M m' m') (A (M w1 w1) (M w2 w2))) ratR.one) (N m')) f hf hm' hmm hm1 hv hw rfl rfl hD hD' hz hz' h
  | inr p =>
    have hmm : ratPos.nn (A m' (N m)) := LoPolar.nn_eq _ (N (A m (N m'))) (by lib_ring) p
    have r := LoSym.lo_glue' m' m w1 w2 v1 v2 (A (A (M (M m' m') (A (M w1 w1) (M w2 w2))) ratR.one) (N m')) (A (A (M (M m m) (A (M v1 v1) (M v2 v2))) ratR.one) (N m)) f hf hm hmm hm1' hw hv rfl rfl hD' hD hz' hz h
    rw [abs_swap (M m' w1) (M m v1), abs_swap (M m' w2) (M m v2)] at r
    exact r

end LoPair

#print axioms LoPair.q_dec
#print axioms LoPair.sum_zero
#print axioms LoPair.abs_zero_eq
#print axioms LoPair.polar_any
#print axioms LoPair.abs_swap
#print axioms LoPair.lo_pair
