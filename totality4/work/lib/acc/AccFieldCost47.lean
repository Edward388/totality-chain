/-
  lib/acc/AccFieldCost47.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F47: the LF table build
  count of the actual table, LFC (n R ps fac f kd B Lm Fs).2, has the explicit bit bound of lf_bits (AccFieldCost45):
  the gate list glOf … (Lm + 1) is the cons cell (layerOf …, kAt …, B, tF …) :: glOf … Lm, so lf_bits applies with
  E = maxEF fac f. This is the middle hypothesis h2 of sat_save_LC (AccFieldCost46).
    LFC_bits
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost46

namespace LibAccFieldCost47
open Found.Pnp815 LibAccSatD LibAccSymClosedMD LibAccSatCostB19 LibAccSatCostB23 LibAccModelTr LibAccFactorD
  LibAccPrimeList LibAccSeedD LibAccRestrict LibAccFactor LibAccSatTable
  LibAccGateI LibAccSatCostB1 LibAccSatCostB11 LibAccSatCostB12 LibAccSatCostB14 LibAccSatCostB15 LibAccSatCostB16
  LibAccSatCostB18 LibAccSatCostB19 LibAccSatCostB20 LibAccLayerC LibAccDepthBd LibAccDepthSeed LibAccTopMajC LibAccTopMajS
  LibAccFold2 LibAccProdBad LibAccMixedField LibAccMixedMaj LibAccMajFinal LibAccGoodSeed LibAccLayerDeg LibAccGatePolL
  LibAccSatCostB7 LibAccSatCostB8 LibAccLucasB LibAccFieldCost34 LibAccFieldCost35 LibAccFieldCost36
  LibAccSatCostB9 LibAccDepth2 LibAccFoldI LibAccFieldCost30 LibAccFieldCost31 LibAccFieldCost32 LibAccFieldCost33
  LibAccFieldCost37 LibAccLayerNorm LibAccFieldCost40 LibAccFieldCost43 LibAccFieldCost44 LibAccFieldCost45
  LibAccToLCGL LibAccSymClosedMD LibAccTimedSlots LibAccToLC LibAccPrimeList

/-- **The LF build count of the actual table has an explicit bit bound.** -/
theorem LFC_bits (K B0 T J Gm : Nat) (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat)
    (Fs : Nat → List (List (List Nat)))
    (hS0 : GLStat (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) (hK : GLK K B0 T (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) (hR : RangeOK Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))
    (hV0 : AllPos (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))
    (hJ : ShJ J Gm (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))))
    (v s l g c x w q' m β γ : Nat)
    (hV : (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))).length + 1 ≤ 2 ^ v) (hP : prodN (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) ≤ 2 ^ s) (hS : LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))) ≤ 2 ^ s)
    (hL : (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)).length ≤ 2 ^ l) (hg : Gm ≤ 2 ^ g) (hc : J * kk (gAu' K B0 T (maxEF fac f) * 2 ^ gWu' K T (maxEF fac f)) (gWu' K T (maxEF fac f)) J ≤ 2 ^ c)
    (ha : (gAu' K B0 T (maxEF fac f) * 2 ^ gWu' K T (maxEF fac f)) + 1 ≤ 2 ^ β) (hv : 3 ^ J * (gWu' K T (maxEF fac f)) + 1 ≤ 2 ^ γ)
    (hx : (3 ^ J * (gWu' K T (maxEF fac f)) + 1) ^ (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)).length ≤ 2 ^ x) (hw : 3 ^ J * (gWu' K T (maxEF fac f)) + 2 ≤ 2 ^ w)
    (hq : (topQ (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) Lm) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) (kAt R ps kd (Lm + 1)) (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))) ≤ 2 ^ q')
    (hN : (DNfun2 (layT (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) []) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1
      (LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))))).2 ≤ 2 ^ m) :
    (LFC n R ps fac f kd B Lm Fs).2 ≤
      2 ^ ((1 + v + s) + (s + l + g + c + β * 3 ^ J * 2 ^ (γ * (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)).length) + x + w + 3) +
        (s + β * 3 ^ J * 2 ^ (γ * (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)).length)) + (q' + 3 + s + m) + 3) :=
  lf_bits K B0 T (maxEF fac f) J Gm Fs _ _ _ _ _ (compF R ps fac f n).2.1 hS0 hK hR hV0 hJ v s l g c x w q' m β γ
    hV hP hS hL hg hc ha hv hx hw hq hN

end LibAccFieldCost47

#print axioms LibAccFieldCost47.LFC_bits
