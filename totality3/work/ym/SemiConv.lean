/-
  ym/SemiConv — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47d-1): neighbouring values of a sequence which is
  log-convex up to a constant and bounded.
  F_0, F_1, … are positive and F_(i+1)² ≤ C F_(i+2) F_i.
    rat     F_1 F_i ≤ C^i F_(i+1) F_0: the ratio of neighbours falls at most by the factor C at each step
    grow    F_1^m F_0 ≤ C^(m(m−1)/2) F_m F_0^m
    root    x^m ≤ y^m gives x ≤ y for m a power of 2 and y ≥ 0
    main    **if F_m ≤ Λ F_0 and C^(m(m−1)/2) Λ ≤ ρ^m, m = 2^e, then F_1 ≤ ρ F_0**
  With Λ = exp(λ), m near λ and C at most exp(1/λ) this gives a constant ρ.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.HolMove
import ym.B3Box

namespace SemiConv

open YMChain UVRec PathShift

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def pw (x : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul x (pw x n)
def tri : Nat → Nat
  | 0 => 0
  | m + 1 => m + tri m

theorem pw_nn (h1 : O.le K.zero K.one) (x : R) (x0 : O.le K.zero x) : ∀ n, O.le K.zero (pw K x n)
  | 0 => h1
  | n + 1 => O.mul_nonneg _ _ x0 (pw_nn h1 x x0 n)
theorem pw_ad (x : R) (n : Nat) : ∀ m, pw K x (m + n) = K.mul (pw K x m) (pw K x n)
  | 0 => by
    rw [Nat.zero_add]
    exact (K.one_mul _).symm
  | m + 1 => by
    rw [Nat.succ_add]
    show K.mul x (pw K x (m + n)) = K.mul (K.mul x (pw K x m)) (pw K x n)
    rw [pw_ad x n m, K.mul_assoc]
theorem pw_mu (x y : R) : ∀ m, pw K (K.mul x y) m = K.mul (pw K x m) (pw K y m)
  | 0 => (K.one_mul _).symm
  | m + 1 => by
    show K.mul (K.mul x y) (pw K (K.mul x y) m) = K.mul (K.mul x (pw K x m)) (K.mul y (pw K y m))
    rw [pw_mu x y m]
    generalize pw K x m = a
    generalize pw K y m = b
    lib_ring

/-- roots of order 2^e -/
theorem root (rt : Rt K O) (h1 : O.le K.zero K.one) (x y : R) (y0 : O.le K.zero y) : ∀ e, O.le (pw K x (2 ^ e)) (pw K y (2 ^ e)) → O.le x y
  | 0, h => by
    have a : ∀ z, pw K z (2 ^ 0) = z := fun z => by
      show K.mul z K.one = z
      rw [K.mul_comm, K.one_mul]
    rw [a, a] at h
    exact h
  | e + 1, h => by
    have q : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by
      show 2 ^ e * 2 = _
      lib_nat
    rw [q, pw_ad, pw_ad] at h
    exact root rt h1 x y y0 e (rt _ _ (pw_nn K O h1 y y0 _) h)

section
variable (F : Nat → R) (C : R) (F0 : ∀ i, Pos K O (F i)) (c0 : O.le K.zero C) (h : ∀ i, O.le (K.mul (F (i + 1)) (F (i + 1))) (K.mul C (K.mul (F (i + 2)) (F i))))

include F0 c0 h in
/-- **the ratio of neighbours** -/
theorem rat : ∀ i, O.le (K.mul (F 1) (F i)) (K.mul (pw K C i) (K.mul (F (i + 1)) (F 0)))
  | 0 => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.mul K.one (K.mul (F 1) (F 0))) (K.neg (K.mul (F 1) (F 0))) = K.zero
    lib_ring)
  | i + 1 => by
    refine B3Box.cancelN K O (F (i + 1)) _ _ (F0 (i + 1)) ?_
    have a := O.mul_nonneg _ _ (F0 1).1 (to_sub K O _ _ (h i))
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 (F0 (i + 2)).1) (to_sub K O _ _ (rat i))
    refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
    show K.add (K.mul (F (i + 1)) (K.mul (K.mul C (pw K C i)) (K.mul (F (i + 2)) (F 0)))) (K.neg (K.mul (F (i + 1)) (K.mul (F 1) (F (i + 1))))) = _
    generalize pw K C i = c
    generalize F (i + 2) = f2
    generalize F (i + 1) = f1
    generalize F i = f
    generalize F 0 = g0
    generalize F 1 = g1
    lib_ring

include F0 c0 h in
/-- **the growth along the sequence** -/
theorem grow (h1 : O.le K.zero K.one) : ∀ m, O.le (K.mul (pw K (F 1) m) (F 0)) (K.mul (pw K C (tri m)) (K.mul (F m) (pw K (F 0) m)))
  | 0 => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.mul K.one (K.mul (F 0) K.one)) (K.neg (K.mul K.one (F 0))) = K.zero
    lib_ring)
  | m + 1 => by
    have a := O.mul_nonneg _ _ (F0 1).1 (to_sub K O _ _ (grow h1 m))
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (pw_nn K O h1 C c0 (tri m)) (pw_nn K O h1 _ (F0 0).1 m)) (to_sub K O _ _ (rat K O F C F0 c0 h m))
    refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
    show K.add (K.mul (pw K C (m + tri m)) (K.mul (F (m + 1)) (K.mul (F 0) (pw K (F 0) m)))) (K.neg (K.mul (K.mul (F 1) (pw K (F 1) m)) (F 0))) = _
    rw [pw_ad]
    generalize pw K C m = c
    generalize pw K C (tri m) = c'
    generalize pw K (F 0) m = p
    generalize pw K (F 1) m = q
    generalize F (m + 1) = f1
    generalize F m = f
    generalize F 0 = g0
    generalize F 1 = g1
    lib_ring

include F0 c0 h in
/-- **neighbouring values** -/
theorem main (rt : Rt K O) (h1 : O.le K.zero K.one) (Λ ρ : R) (ρ0 : O.le K.zero ρ) (e : Nat) (hΛ : O.le (F (2 ^ e)) (K.mul Λ (F 0)))
    (hρ : O.le (K.mul (pw K C (tri (2 ^ e))) Λ) (pw K ρ (2 ^ e))) : O.le (F 1) (K.mul ρ (F 0)) := by
  refine root K O rt h1 _ _ (O.mul_nonneg _ _ ρ0 (F0 0).1) e ?_
  refine B3Box.cancelN K O (F 0) _ _ (F0 0) ?_
  have p0 := pw_nn K O h1 _ (F0 0).1 (2 ^ e)
  have a := grow K O F C F0 c0 h h1 (2 ^ e)
  have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (pw_nn K O h1 C c0 (tri (2 ^ e))) p0) (to_sub K O _ _ hΛ)
  have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ (F0 0).1 p0) (to_sub K O _ _ hρ)
  rw [pw_mu]
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ a) b) c) ?_
  generalize pw K C (tri (2 ^ e)) = c'
  generalize pw K (F 0) (2 ^ e) = p
  generalize pw K (F 1) (2 ^ e) = q
  generalize pw K ρ (2 ^ e) = r
  generalize F (2 ^ e) = f
  generalize F 0 = g0
  lib_ring
end

end SemiConv

#print axioms SemiConv.root
#print axioms SemiConv.rat
#print axioms SemiConv.grow
#print axioms SemiConv.main
