/-
  ns/EnstEnergy.lean — T37 goal G795cnB2 (fixed truncation): if every frequency of the list has |k|^2 <= W, the
  weighted sum of |a_k|^2 with weights |k|^2 is at most W times the plain sum; on box R this bounds the enstrophy
  (ns/GalerkinQ.enstrophy) by W times the energy, so for a fixed truncation the energy bound of good runs
  (ns/GoodEnergy) bounds the enstrophy (not uniformly in R).
    weighted_le   the list statement
    enst_le       enstrophy R a <= W * (box sum of |a_k|^2)
  Lean 4 core plus ns/GoodEnergy. Proofs by hand.
-/
import ns.GoodEnergy

namespace EnstEnergy
open LibRat LibRing GalerkinQ GalerkinCN FlatV

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Weighted sums with weights at most W.** -/
theorem weighted_le (W : Q) (a : K3 → V) : ∀ l : List K3, (∀ k, k ∈ l → ratPos.nn (A W (N (k2 k)))) →
    ratPos.nn (A (M W (lsumK (fun k => vnorm2 (a k)) l)) (N (lsumK (fun k => M (k2 k) (vnorm2 (a k))) l)))
  | [], _ => by
    show ratPos.nn (A (M W ratR.zero) (N ratR.zero))
    exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero
  | k :: l, h => by
    have ih := weighted_le W a l (fun k' hk' => h k' (List.Mem.tail _ hk'))
    have hk := ratPos.nn_mul _ _ (h k (List.Mem.head _)) (CNEnergyQ.vn_nn (a k))
    show ratPos.nn (A (M W (A (vnorm2 (a k)) (lsumK (fun k => vnorm2 (a k)) l)))
      (N (A (M (k2 k) (vnorm2 (a k))) (lsumK (fun k => M (k2 k) (vnorm2 (a k))) l))))
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hk ih)

/-- **Enstrophy at most W times the energy** when |k|^2 <= W on box R. -/
theorem enst_le (R : Nat) (W : Q) (a : K3 → V) (hW : ∀ k, k ∈ box R → ratPos.nn (A W (N (k2 k)))) :
    ratPos.nn (A (M W (lsumK (fun k => vnorm2 (a k)) (box R))) (N (enstrophy R a))) := by
  have e : enstrophy R a = lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R) :=
    GoodEnergy.qsum_eq _ (box R)
  rw [e]
  exact weighted_le W a (box R) hW

end EnstEnergy

#print axioms EnstEnergy.weighted_le
#print axioms EnstEnergy.enst_le
