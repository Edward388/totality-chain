/-
  lib/ThetaD0.lean — T46 shared library (G1539–G1540, agent3 T45 6f-A′-1): a quantitative lower bound for the odd
  Gaussian sum and the split of agent3's D_0 into the odd sum and the alternating moment.

    S_M(x)      Σ_{i<M} 2x^{k²}(1 − k²(1 − x²)), k = 2i + 1                     (LibThetaOddTel.ssum oddT)
    A_K(x)      Σ_{k=1}^{K} (−1)^k k² x^{k²}                                    (altA)
    D0 x M K    Σ_{k=2}^{K+1} (−1)^k 2k² x^{k²+3} + Σ_{i=1}^{M} 2x^{k²+1}(1 − k²(1 − x²))
    oddsum_lower1   0 ≤ x ≤ 1 ⇒ 2x³(1 − x) + 2(M+1) x^{(2M+2)²} ≤ S_{M+1}(x)
    D0_eq       D0 x M K = x·S_{M+1}(x) + 2x³ A_{K+1}(x)                  (any commutative ring)
    D0_lower    0 ≤ x ≤ 1 ⇒ 2x⁴(1 − x) + 2x³ A_{K+1}(x) ≤ D0 x M K
  So D_0 ≥ 0 reduces to the alternating moment: A_{K+1}(x) ≥ −x(1 − x).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaQPos

namespace LibThetaD0
open DetChain LibRing YMChain LibThetaOddTel LibThetaQPos

variable {R : Type} (K : CRing R)

/-- (−1)^k k² x^{k²} for k = j + 1. -/
def altT (x : R) (j : Nat) : R :=
  K.mul (pw K (K.neg K.one) (j + 1)) (K.mul (K.mul (castN K (j + 1)) (castN K (j + 1))) (pw K x ((j + 1) * (j + 1))))

/-- A_K(x) = Σ_{k=1}^{K} (−1)^k k² x^{k²}. -/
def altA (x : R) (n : Nat) : R := ssum K (altT K x) n

/-- D_0 with the two brackets of 6f-A′-1 (k = j + 2 in the first, k = 2i + 3 in the second). -/
def D0 (x : R) (M Kk : Nat) : R :=
  K.add (ssum K (fun j => K.mul (K.add K.one K.one) (K.mul (altT K x (j + 1)) (K.mul x (K.mul x x)))) Kk)
    (ssum K (fun i => K.mul x (oddT K x (i + 1))) M)

theorem ssum_succ' (f : Nat → R) : ∀ n, ssum K f (n + 1) = K.add (f 0) (ssum K (fun i => f (i + 1)) n)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; lib_ring
  | n + 1 => by
    show K.add (ssum K f (n + 1)) (f (n + 1)) = K.add (f 0) (K.add (ssum K (fun i => f (i + 1)) n) (f (n + 1)))
    rw [ssum_succ' f n]; lib_ring

theorem ssum_mul (c : R) (f : Nat → R) : ∀ n, ssum K (fun i => K.mul c (f i)) n = K.mul c (ssum K f n)
  | 0 => by show K.zero = K.mul c K.zero; lib_ring
  | n + 1 => by
    show K.add (ssum K (fun i => K.mul c (f i)) n) (K.mul c (f n)) = K.mul c (K.add (ssum K f n) (f n))
    rw [ssum_mul c f n]; lib_ring

theorem ssum_mul_r (c : R) (f : Nat → R) : ∀ n, ssum K (fun i => K.mul (f i) c) n = K.mul (ssum K f n) c
  | 0 => by show K.zero = K.mul K.zero c; lib_ring
  | n + 1 => by
    show K.add (ssum K (fun i => K.mul (f i) c) n) (K.mul (f n) c) = K.mul (K.add (ssum K f n) (f n)) c
    rw [ssum_mul_r c f n]; lib_ring

theorem oddT_zero (x : R) : oddT K x 0 = K.mul (K.add K.one K.one) (K.mul x (K.mul x x)) := by
  unfold oddT
  show K.mul (K.add K.one K.one) (K.mul (pw K x 1)
    (sub K K.one (K.mul (K.mul (K.add (K.add K.zero K.zero) K.one) (K.add (K.add K.zero K.zero) K.one)) (sub K K.one (K.mul x x))))) = _
  show K.mul (K.add K.one K.one) (K.mul (K.mul K.one x)
    (sub K K.one (K.mul (K.mul (K.add (K.add K.zero K.zero) K.one) (K.add (K.add K.zero K.zero) K.one)) (sub K K.one (K.mul x x))))) = _
  unfold sub; lib_ring

theorem altT_zero (x : R) : altT K x 0 = K.neg x := by
  unfold altT
  show K.mul (K.mul K.one (K.neg K.one)) (K.mul (K.mul (K.add K.one K.zero) (K.add K.one K.zero)) (K.mul K.one x)) = _
  lib_ring

/-- **D_0 split.** D0 x M K = x·S_{M+1}(x) + 2x³A_{K+1}(x). -/
theorem D0_eq (x : R) (M Kk : Nat) :
    D0 K x M Kk
      = K.add (K.mul x (ssum K (oddT K x) (M + 1))) (K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x x))) (altA K x (Kk + 1))) := by
  unfold D0 altA
  rw [ssum_succ' K (oddT K x) M, ssum_succ' K (altT K x) Kk, oddT_zero, altT_zero,
    ssum_mul K x (fun i => oddT K x (i + 1)),
    ssum_mul K (K.add K.one K.one) (fun j => K.mul (altT K x (j + 1)) (K.mul x (K.mul x x))),
    ssum_mul_r K (K.mul x (K.mul x x)) (fun j => altT K x (j + 1))]
  generalize ssum K (fun i => oddT K x (i + 1)) M = S
  generalize ssum K (fun j => altT K x (j + 1)) Kk = A
  lib_ring

section Ord
variable (O : ORing K)

theorem ssum_ge0 (f : Nat → R) (hf : ∀ i, O.le K.zero (f i)) : ∀ n, O.le (f 0) (ssum K f (n + 1))
  | 0 => by
    show O.le (f 0) (K.add K.zero (f 0))
    have e : K.add K.zero (f 0) = f 0 := by lib_ring
    rw [e]; exact O.le_refl _
  | n + 1 => by
    show O.le (f 0) (K.add (ssum K f (n + 1)) (f (n + 1)))
    have h := O.add_le_add _ _ _ _ (ssum_ge0 f hf n) (hf (n + 1))
    have e : K.add (f 0) K.zero = f 0 := by lib_ring
    rw [e] at h; exact h

/-- **Quantitative lower bound.** 0 ≤ x ≤ 1 ⇒ 2x³(1 − x) + 2(M+1)x^{(2M+2)²} ≤ S_{M+1}(x). -/
theorem oddsum_lower1 (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (M : Nat) :
    O.le (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x x))) (sub K K.one x))
        (K.mul (K.add (castN K (M + 1)) (castN K (M + 1))) (pw K x ((2 * (M + 1)) * (2 * (M + 1))))))
      (ssum K (oddT K x) (M + 1)) := by
  rw [tel K x (M + 1)]
  have s := ssum_ge0 K O (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) (q_nonneg K O h10 x hx0 hx1) M
  have e0 : K.mul (pw K x ((2 * 0) * (2 * 0))) (qpoly K x 0)
      = K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x x))) (sub K K.one x) := by
    unfold qpoly
    show K.mul K.one (K.add (K.add (K.add (K.add K.zero K.zero) (K.neg (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one))
      (K.mul K.zero (K.add K.zero K.one))) (pw K x 1)))) (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add (K.add K.zero K.zero) K.one) (K.add (K.add K.zero K.zero) K.one))) (K.mul (K.mul (K.mul K.one x) x) x)))
      (K.neg (K.mul (K.add (K.add K.zero K.zero) (K.add K.one K.one)) (K.mul (K.mul (K.mul (K.mul K.one x) x) x) x)))) = _
    unfold sub; lib_ring
  rw [e0] at s
  exact O.add_le_add _ _ _ _ s (O.le_refl _)

/-- **D_0 lower bound.** 0 ≤ x ≤ 1 ⇒ 2x⁴(1 − x) + 2x³A_{K+1}(x) ≤ D0 x M K. -/
theorem D0_lower (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (M Kk : Nat) :
    O.le (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x (K.mul x x)))) (sub K K.one x))
        (K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x x))) (altA K x (Kk + 1))))
      (D0 K x M Kk) := by
  rw [D0_eq K x M Kk]
  have h := oddsum_lower1 K O h10 x hx0 hx1 M
  have hb : O.le K.zero (K.mul (K.add (castN K (M + 1)) (castN K (M + 1))) (pw K x ((2 * (M + 1)) * (2 * (M + 1))))) :=
    O.mul_nonneg _ _ (add_nn K O (cast_nn K O _) (cast_nn K O _)) (LibChebPow.pw_nonneg K O x hx0 _)
  have h' := O.le_trans _ _ _ (by
      have t := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x x))) (sub K K.one x))) hb
      have e : K.add (K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x x))) (sub K K.one x)) K.zero
          = K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x x))) (sub K K.one x) := by lib_ring
      rw [e] at t; exact t) h
  have hx := O.mul_le_mul_right _ _ _ h' hx0
  have t := O.add_le_add _ _ _ _ hx (O.le_refl (K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x x))) (altA K x (Kk + 1))))
  have e1 : K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x x))) (sub K K.one x)) x
      = K.mul (K.mul (K.add K.one K.one) (K.mul x (K.mul x (K.mul x x)))) (sub K K.one x) := by lib_ring
  have e2 : K.mul (ssum K (oddT K x) (M + 1)) x = K.mul x (ssum K (oddT K x) (M + 1)) := K.mul_comm _ _
  rw [e1, e2] at t; exact t

end Ord

end LibThetaD0

#print axioms LibThetaD0.D0_eq
#print axioms LibThetaD0.oddsum_lower1
#print axioms LibThetaD0.D0_lower

#print axioms LibThetaD0.ssum_succ'
#print axioms LibThetaD0.ssum_mul
#print axioms LibThetaD0.ssum_mul_r
#print axioms LibThetaD0.oddT_zero
#print axioms LibThetaD0.altT_zero
#print axioms LibThetaD0.ssum_ge0
