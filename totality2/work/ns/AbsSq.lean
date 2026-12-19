/-
  ns/AbsSq.lean — T37 goal G795cnB-S4b (the l^1 weight is below the square weight on integer modes): for an integer a,
  |a| <= a^2, hence for every mode |k|_1 = |k1| + |k2| + |k3| <= |k|^2, and for x >= 0 the weighted sums satisfy
  sum |k|_1 x_k <= sum |k|^2 x_k. This turns the |L|_{1,1} factor of ns/NonlinSum into the dissipation sum of the
  implicit step (ns/WienerStep).
    abs_le_sq    |a| <= a^2
    l1_le_k2     |k|_1 <= |k|^2
    wsum_le      sum |k|_1 x_k <= sum |k|^2 x_k
  Lean 4 core plus ns/ProjBd, ns/ShiftSum. Proofs by hand.
-/
import ns.ProjBd
import ns.ShiftSum

namespace AbsSq
open LibRat LibRing GalerkinQ FlatV BdLip CxBd ProjBd ShiftSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|a| <= a^2 for an integer a.** -/
theorem abs_le_sq (a : Int) : ratPos.nn (A (M (qI a) (qI a)) (N (qAbs a))) := by
  rw [← qabs_sq a]
  show ratPos.nn (A (M (qI (Int.ofNat a.natAbs)) (qI (Int.ofNat a.natAbs))) (N (qI (Int.ofNat a.natAbs))))
  generalize a.natAbs = m
  cases m with
  | zero =>
    have e : qI (Int.ofNat 0) = ratR.zero := rfl
    rw [e]
    exact ShiftSum.nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero
  | succ j =>
    have e : qI (Int.ofNat (j + 1)) = A (qI (Int.ofNat j)) ratR.one := by
      rw [show Int.ofNat (j + 1) = Int.ofNat j + Int.ofNat 1 from rfl, ← CrossBasis.qI_add]
      rfl
    rw [e]
    exact ShiftSum.nn_eq _ (A (M (qI (Int.ofNat j)) (qI (Int.ofNat j))) (qI (Int.ofNat j)))
      (by generalize qI (Int.ofNat j) = x; lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_sq _) (nn_nat j))

/-- **|k|_1 <= |k|^2.** -/
theorem l1_le_k2 (k : K3) : ratPos.nn (A (k2 k) (N (A (A (qAbs k.1) (qAbs k.2.1)) (qAbs k.2.2)))) := by
  rw [k2_eq]
  exact ShiftSum.nn_eq _ (A (A (A (M (qI k.1) (qI k.1)) (N (qAbs k.1))) (A (M (qI k.2.1) (qI k.2.1)) (N (qAbs k.2.1))))
      (A (M (qI k.2.2) (qI k.2.2)) (N (qAbs k.2.2))))
    (by
      generalize qI k.1 = a
      generalize qI k.2.1 = b
      generalize qI k.2.2 = c
      generalize qAbs k.1 = x
      generalize qAbs k.2.1 = y
      generalize qAbs k.2.2 = z
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (abs_le_sq _) (abs_le_sq _)) (abs_le_sq _))

/-- **sum |k|_1 x_k <= sum |k|^2 x_k for x >= 0.** -/
theorem wsum_le (x : K3 → Q) (hx : ∀ k, ratPos.nn (x k)) (l : List K3) :
    ratPos.nn (A (lsumK (fun k => M (k2 k) (x k)) l)
      (N (lsumK (fun k => M (A (A (qAbs k.1) (qAbs k.2.1)) (qAbs k.2.2)) (x k)) l))) :=
  lsum_le _ _ (fun k => ShiftSum.nn_eq _ (M (A (k2 k) (N (A (A (qAbs k.1) (qAbs k.2.1)) (qAbs k.2.2)))) (x k))
    (by
      generalize k2 k = a
      generalize A (A (qAbs k.1) (qAbs k.2.1)) (qAbs k.2.2) = b
      generalize x k = c
      lib_ring)
    (ratPos.nn_mul _ _ (l1_le_k2 k) (hx k))) l

end AbsSq

#print axioms AbsSq.abs_le_sq
#print axioms AbsSq.l1_le_k2
#print axioms AbsSq.wsum_le
