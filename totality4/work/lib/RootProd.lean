/-
  lib/RootProd.lean — T46 shared library, cycle 421 (G88): with distinct roots, det C = Π r_i.

  Commutative ring without zero divisors (no inverses needed), C = LibCompanion.comp c n, r_0, …, r_n distinct roots of p:
    DW          (diag(r) W)_{ij} = r_i W_{ij}
    det_roots   det C = Π_{i≤n} r_i
    vieta_c0    Π_{i≤n} r_i = (−1)^n (−c_0)        (combined with Companion.det_comp; Vieta's constant term)
  (Expand det(W C) = det(diag(r) W) via DetMul and cancel det W ≠ 0 (VandDet.vand_ne).)
  Lean 4 core only, no axioms.
-/
import lib.Psum2Roots

namespace LibRootProd
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibRootPsum LibCircDet

variable {R : Type} (K : CRing R) (c : Nat → R) (n : Nat) (r : Nat → R)
  (hroot : ∀ i, i < n + 1 → K.add (pw K (r i) (n + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K (r i) l)) (rng (n + 1))) = K.zero)

theorem DW (i j : Nat) (hi : i < n + 1) :
    mmul (toSemi K) (n + 1) (dg K r) (W K r) i j = K.mul (r i) (W K r i j) := by
  show sum (toSemi K) (fun l => K.mul (K.mul (r l) (indK (toSemi K) (decide (i = l)))) (W K r l j)) (rng (n + 1)) = _
  rw [sum_ext (toSemi K) _ (fun l => K.mul (indK (toSemi K) (decide (l = i))) (K.mul (r l) (W K r l j))) (fun l => by
    rw [LibGS.decide_congr (p := i = l) (q := l = i) Eq.symm Eq.symm]; lib_ring)]
  exact LibDetKernel.pick_rng K (n + 1) i hi _

include hroot in
/-- **det C = Π r_i.** -/
theorem det_roots (hK : NoZD K) (h10 : K.one ≠ K.zero) (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j) :
    det K (n + 1) (comp K c n) = prodN K r (n + 1) := by
  have e : K.mul (det K (n + 1) (W K r)) (det K (n + 1) (comp K c n)) = K.mul (det K (n + 1) (W K r)) (prodN K r (n + 1)) := by
    rw [← LibDetMul.det_mul, ← det_diag K (n + 1) r, K.mul_comm (det K (n + 1) (W K r)), ← LibDetMul.det_mul]
    exact det_ext K (n + 1) _ _ (fun i j hi hj => by
      show mmul (toSemi K) (n + 1) (W K r) (comp K c n) i j = mmul (toSemi K) (n + 1) (dg K r) (W K r) i j
      rw [WC K c n r hroot i j hi hj, DW K n r i j hi])
  exact LibNoZD.mul_cancel K hK _ _ _ (LibVandDet.vand_ne K hK h10 (n + 1) r hdist) e

include hroot in
/-- **Π r_i = (−1)^n (−c_0).** -/
theorem vieta_c0 (hK : NoZD K) (h10 : K.one ≠ K.zero) (hdist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → r i ≠ r j) :
    prodN K r (n + 1) = K.mul (sg K n) (K.neg (c 0)) := by
  rw [← det_roots K c n r hroot hK h10 hdist]; exact LibCompanion.det_comp K c n

end LibRootProd

#print axioms LibRootProd.DW
#print axioms LibRootProd.det_roots
#print axioms LibRootProd.vieta_c0
