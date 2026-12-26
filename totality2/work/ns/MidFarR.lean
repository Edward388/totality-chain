/-
  ns/MidFarR.lean — T37 goal G795cnB2-S6f (the far midpoint branch with explicit shell constants): under the hypotheses
  of ns/MidOut3.mid_out3, with the shell L chosen so that 16 * 135/(L+1) * E_m <= nu^2 (ns/LatTailQ.tail_box bounds
  H_L by 135/(L+1)) and Z = h^2 nu^2 P nonzero, the low-mode count C_L <= (2L+1)^3 (ns/ChiCount.chi_box) gives
      2 h nu (E_m - E_a) - eps <= 4 h^2 (2L+1)^3 V E_m.
    ens_nn, en_nn   the enstrophy and energy sums are nonnegative
    nn4             nonnegativity of 4x
    hh_of           16 H_L E_m <= nu^2 from the shell choice
    mid_far         the statement
  Lean 4 core plus ns/MidOut3, ns/ChiCount, ns/PicardSize. Proofs by hand.
-/
import ns.MidOut3
import ns.ChiCount
import ns.PicardSize

namespace MidFarR
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS MidOut3

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F2" => A ratR.one ratR.one
local notation "F4" => A F2 F2
local notation "F8" => A F4 F4
local notation "F16" => A F8 F8

theorem ens_nn (R : Nat) (u : K3 → V) : ratPos.nn (Ens R u) :=
  CNEnergyBox.lsum_nn _ (fun k => ratPos.nn_mul _ _ (CNEnergyBox.k2_nn k) (CNEnergyQ.vn_nn _)) (box R)

theorem en_nn (R : Nat) (u : K3 → V) : ratPos.nn (lsumK (TriadSplit.Vk u) (box R)) :=
  CNEnergyBox.lsum_nn _ (fun _k => CNEnergyQ.vn_nn _) (box R)

theorem nn4 (x : Q) (h : ratPos.nn x) : ratPos.nn (M F4 x) := by
  have e : M F4 x = M F2 (M F2 x) := by lib_ring
  rw [e]
  exact MidOut3.nn2 _ (MidOut3.nn2 _ h)

/-- **16 H_L E <= nu^2 from the shell choice.** -/
theorem hh_of (ν H T E : Q) (hE : ratPos.nn E) (hT : ratPos.nn (A T (N H)))
    (hL : ratPos.nn (A (M ν ν) (N (M F16 (M T E))))) : ratPos.nn (A (M ν ν) (N (M F16 (M H E)))) := by
  have e : A (M ν ν) (N (M F16 (M H E))) = A (A (M ν ν) (N (M F16 (M T E)))) (M (M F8 (M F2 E)) (A T (N H))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ hL (ratPos.nn_mul _ _ (MidOut3.nn8 _ (MidOut3.nn2 _ hE)) hT)

/-- **The far branch with explicit shell constants.** -/
theorem mid_far (R L : Nat) (ν h eps : Q) (hν : ratPos.nn ν) (hh : ratPos.nn h) (a b : K3 → V)
    (gm : GoodState R (mid a b))
    (hr : ratPos.nn (A eps (N (lsumK (fun k => vnorm2 (cnRes R ν h a b k)) (box R)))))
    (hY : ratPos.nn (A (M (M F2 (M h ν)) (A (Ens R (mid a b)) (N (Ens R a)))) (N eps)))
    (hL : ratPos.nn (A (M ν ν) (N (M F16 (M (M (castN ratR 135) (LatticeSum.iv ratR invQ (L + 1)))
      (Ens R (mid a b)))))))
    (hZ : M F4 (M (M (M h h) (M ν ν)) (StretchSq.Pst R (mid a b))) ≠ zeroQ) :
    ratPos.nn (A (M (M F4 (M h h)) (M (castN ratR ((2 * L + 1) * ((2 * L + 1) * (2 * L + 1))))
        (M (lsumK (TriadSplit.Vk (mid a b)) (box R)) (Ens R (mid a b)))))
      (N (A (M (M F2 (M h ν)) (A (Ens R (mid a b)) (N (Ens R a)))) (N eps)))) := by
  have hE := ens_nn R (mid a b)
  have hV := en_nn R (mid a b)
  have hH := hh_of ν _ _ _ hE (LatTailQ.tail_box R L) hL
  have o := MidOut3.mid_out3 R L ν h eps hν hh a b gm hr hY hH
  have hZn : ratPos.nn (M F4 (M (M (M h h) (M ν ν)) (StretchSq.Pst R (mid a b)))) :=
    nn4 _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq h) (ratPos.nn_sq ν))
      (StretchSq.pst_nn R (mid a b)))
  have c := PicardSize.nn_cancel _ _ hZn hZ o
  have cb := ChiCount.chi_box R L
  revert cb
  revert c
  generalize A (M (M F2 (M h ν)) (A (Ens R (mid a b)) (N (Ens R a)))) (N eps) = Y
  generalize lsumK (TriadSplit.chi L) (box R) = C
  generalize castN ratR ((2 * L + 1) * ((2 * L + 1) * (2 * L + 1))) = K
  revert hV
  revert hE
  generalize lsumK (TriadSplit.Vk (mid a b)) (box R) = Vv
  generalize Ens R (mid a b) = E
  intro hE hV c cb
  have e : A (M (M F4 (M h h)) (M K (M Vv E))) (N Y)
      = A (A (M (M F4 (M h h)) (M C (M Vv E))) (N Y)) (M (M (M F4 (M h h)) (M Vv E)) (A K (N C))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ c (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (nn4 _ (ratPos.nn_sq h))
    (ratPos.nn_mul _ _ hV hE)) cb)

end MidFarR

#print axioms MidFarR.ens_nn
#print axioms MidFarR.en_nn
#print axioms MidFarR.nn4
#print axioms MidFarR.hh_of
#print axioms MidFarR.mid_far
