/-
  lib/PolyZero.lean — T46 shared library, cycle 431 (G98): a polynomial with too many roots is 0 (integral domain).

  Commutative ring without zero divisors (no inverses needed), distinct points r_0, …, r_n:
    kernel_zero   W a = 0 (W_ij = r_i^j) ⇒ a_j = 0  (j ≤ n)          (adjL W · W = det W · I, det W ≠ 0)
    poly_zero     Σ_{j≤n} a_j r_i^j = 0 (all i ≤ n) ⇒ a_j = 0       (a polynomial of degree ≤ n vanishing at n+1 points)
    poly_eq       two polynomials of degree ≤ n agreeing at n+1 points have equal coefficients
  (VietaFull used LinSolve over a field; here Adjugate.adjL_left over an integral domain.)
  Lean 4 core only, no axioms.
-/
import lib.VietaFull

namespace LibPolyZero
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero)

include hK h10 in
theorem kernel_zero (n : Nat) (r : Nat → R) (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j)
    (a : Nat → R) (h : ∀ i, i < n + 1 → mvec (toSemi K) (n + 1) (LibVandDet.vand K r) a i = K.zero)
    (j : Nat) (hj : j < n + 1) : a j = K.zero := by
  have hdet := LibVandDet.vand_ne K hK h10 (n + 1) r hdist
  have e1 : mvec (toSemi K) (n + 1) (mmul (toSemi K) (n + 1) (LibAdj.adjL K (n + 1) (LibVandDet.vand K r)) (LibVandDet.vand K r)) a j
      = K.mul (det K (n + 1) (LibVandDet.vand K r)) (a j) := by
    show sum (toSemi K) (fun l => K.mul (mmul (toSemi K) (n + 1) (LibAdj.adjL K (n + 1) (LibVandDet.vand K r)) (LibVandDet.vand K r) j l) (a l)) (rng (n + 1)) = _
    rw [sum_ext_mem (toSemi K) _ (fun l => K.mul (indK (toSemi K) (decide (l = j))) (K.mul (det K (n + 1) (LibVandDet.vand K r)) (a l))) (rng (n + 1))
      (fun l hl => by
        rw [LibAdj.adjL_left K (n + 1) _ j l hj (LibBinom.mem_rng hl)]
        show K.mul (K.mul (indK (toSemi K) (decide (l = j))) _) _ = _; lib_ring)]
    exact LibDetKernel.pick_rng K (n + 1) j hj _
  have e2 : mvec (toSemi K) (n + 1) (mmul (toSemi K) (n + 1) (LibAdj.adjL K (n + 1) (LibVandDet.vand K r)) (LibVandDet.vand K r)) a j
      = K.zero := by
    refine Eq.trans (mvec_mmul (toSemi K) (n + 1) _ _ a j) ?_
    refine Eq.trans (LibLinSolve.mvec_congr K (n + 1) _ _ (fun _ => K.zero) j (fun i hi => h i hi)) ?_
    show sum (toSemi K) (fun l => K.mul _ K.zero) (rng (n + 1)) = K.zero
    exact (sum_ext (toSemi K) _ (fun _ => K.zero) (fun l => by lib_ring) _).trans (sum_zero (toSemi K) _)
  rw [e1] at e2
  cases hK _ _ e2 with
  | inl e => exact absurd e hdet
  | inr e => exact e

include hK h10 in
/-- **Σ_{j≤n} a_j r_i^j = 0 (all i ≤ n) ⇒ a = 0.** -/
theorem poly_zero (n : Nat) (r : Nat → R) (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j)
    (a : Nat → R) (h : ∀ i, i < n + 1 → sum (toSemi K) (fun l => K.mul (a l) (pw K (r i) l)) (rng (n + 1)) = K.zero)
    (j : Nat) (hj : j < n + 1) : a j = K.zero :=
  kernel_zero K hK h10 n r hdist a (fun i hi => by
    show sum (toSemi K) (fun l => K.mul (pw K (r i) l) (a l)) (rng (n + 1)) = K.zero
    rw [sum_ext (toSemi K) _ (fun l => K.mul (a l) (pw K (r i) l)) (fun l => K.mul_comm _ _)]
    exact h i hi) j hj

include hK h10 in
/-- **Two polynomials of degree ≤ n agreeing at n+1 points have equal coefficients.** -/
theorem poly_eq (n : Nat) (r : Nat → R) (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j)
    (a b : Nat → R)
    (h : ∀ i, i < n + 1 → sum (toSemi K) (fun l => K.mul (a l) (pw K (r i) l)) (rng (n + 1))
      = sum (toSemi K) (fun l => K.mul (b l) (pw K (r i) l)) (rng (n + 1)))
    (j : Nat) (hj : j < n + 1) : a j = b j := by
  have := poly_zero K hK h10 n r hdist (fun l => K.add (a l) (K.neg (b l))) (fun i hi => by
    have e : sum (toSemi K) (fun l => K.mul (K.add (a l) (K.neg (b l))) (pw K (r i) l)) (rng (n + 1))
        = K.add (sum (toSemi K) (fun l => K.mul (a l) (pw K (r i) l)) (rng (n + 1)))
            (K.neg (sum (toSemi K) (fun l => K.mul (b l) (pw K (r i) l)) (rng (n + 1)))) := by
      rw [← LibSum.sum_neg]
      refine Eq.trans ?_ (sum_add (toSemi K) _ _ _)
      exact sum_ext (toSemi K) _ _ (fun l => by show _ = K.add (K.mul (a l) _) (K.neg (K.mul (b l) _)); lib_ring) _
    rw [e, h i hi]; lib_ring) j hj
  have e3 : K.add (a j) (K.neg (b j)) = K.zero := this
  rw [show a j = K.add (K.add (a j) (K.neg (b j))) (b j) by lib_ring, e3]; lib_ring

end LibPolyZero

#print axioms LibPolyZero.kernel_zero
#print axioms LibPolyZero.poly_zero
#print axioms LibPolyZero.poly_eq
