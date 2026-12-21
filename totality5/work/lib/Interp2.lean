/-
  lib/Interp2.lean — T46 shared library, cycle 432 (G99): existence and uniqueness of polynomial interpolation.

  Field (nonzero elements have inverses), distinct points r_0, …, r_n, values y_0, …, y_n:
    interp_exists   ∃ a, ∀ i ≤ n, Σ_{j≤n} a_j r_i^j = y_i          (LinSolve.solve_exists, Vandermonde)
    interp_unique   polynomials of degree ≤ n with the same values have the same coefficients      (PolyZero.poly_eq; an integral domain suffices)
  Lean 4 core only, no axioms.
-/
import lib.PolyZero

namespace LibInterp2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero)

include hK h10 in
/-- **An interpolating polynomial exists.** -/
theorem interp_exists (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one) (n : Nat) (r y : Nat → R)
    (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j) :
    ∃ a : Nat → R, ∀ i, i < n + 1 → sum (toSemi K) (fun j => K.mul (a j) (pw K (r i) j)) (rng (n + 1)) = y i := by
  have ⟨d', hd'⟩ := hinv _ (LibVandDet.vand_ne K hK h10 (n + 1) r hdist)
  refine ⟨mvec (toSemi K) (n + 1) (fun j k => K.mul d' (LibAdj.adj K (n + 1) (LibVandDet.vand K r) j k)) y, fun i hi => ?_⟩
  refine Eq.trans ?_ (LibLinSolve.solve_exists K (n + 1) (LibVandDet.vand K r) d' hd' y i hi)
  exact sum_ext (toSemi K) _ _ (fun j => K.mul_comm _ _) _

include hK h10 in
/-- **The interpolating polynomial is unique.** -/
theorem interp_unique (n : Nat) (r y : Nat → R) (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j)
    (a b : Nat → R)
    (ha : ∀ i, i < n + 1 → sum (toSemi K) (fun j => K.mul (a j) (pw K (r i) j)) (rng (n + 1)) = y i)
    (hb : ∀ i, i < n + 1 → sum (toSemi K) (fun j => K.mul (b j) (pw K (r i) j)) (rng (n + 1)) = y i)
    (j : Nat) (hj : j < n + 1) : a j = b j :=
  LibPolyZero.poly_eq K hK h10 n r hdist a b (fun i hi => (ha i hi).trans (hb i hi).symm) j hj

end LibInterp2

#print axioms LibInterp2.interp_exists
#print axioms LibInterp2.interp_unique
