/-
  lib/acc/AccFieldCost45.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F45: the counted table
  build has an explicit bit bound. Chaining lf_closed (AccFieldCost40), ux_bits (AccFieldCost43) and rhs_bits
  (AccFieldCost44): from bit bounds of the vector count, the copy count S, the layer count L, Gm, the level factor,
  a + 1 ≤ 2^β, 3^J W + 1 ≤ 2^γ, X, the top quotient and the norm Nn,
      (lfC …).2 ≤ 2^(Hb),  Hb = (1+v+s) + (s+l+g+c+β·3^J·2^(γL)+x+w+3) + (s+β·3^J·2^(γL)) + (q'+3+s+m) + 3   (lf_bits)
  So the condition "build cost ≤ 2^n'" of sat_save_pow (AccFieldCost41) follows from Hb ≤ n' for the table part.
    lf_bits
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost44

namespace LibAccFieldCost45
open LibAccGateI LibAccSatCostB1 LibAccSatCostB11 LibAccSatCostB12 LibAccSatCostB14 LibAccSatCostB15 LibAccSatCostB16
  LibAccSatCostB18 LibAccSatCostB19 LibAccSatCostB20 LibAccLayerC LibAccDepthBd LibAccDepthSeed LibAccTopMajC LibAccTopMajS
  LibAccFold2 LibAccProdBad LibAccMixedField LibAccMixedMaj LibAccMajFinal LibAccGoodSeed LibAccLayerDeg LibAccGatePolL
  LibAccSatCostB7 LibAccSatCostB8 LibAccLucasB LibAccFieldCost34 LibAccFieldCost35 LibAccFieldCost36
  LibAccSatCostB9 LibAccDepth2 LibAccFoldI LibAccFieldCost30 LibAccFieldCost31 LibAccFieldCost32 LibAccFieldCost33
  LibAccFieldCost37 LibAccLayerNorm LibAccFieldCost40 LibAccFieldCost43 LibAccFieldCost44

/-- **The counted table build has an explicit bit bound.** -/
theorem lf_bits (K B T E J Gm : Nat) (Fs : Nat → List (List (List Nat))) (gs : List LG) (k n t : Nat) (Gl : GL) (w0 : Nat)
    (hS0 : GLStat E ((gs, k, n, t) :: Gl)) (hK : GLK K B T ((gs, k, n, t) :: Gl)) (hR : RangeOK Fs ((gs, k, n, t) :: Gl))
    (hV0 : AllPos (vecsOf Fs ((gs, k, n, t) :: Gl)))
    (hJ : ShJ J Gm ((gs, k, n, t) :: Gl) (bdOf E ((gs, k, n, t) :: Gl)) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl)))))
    (v s l g c x w q' m β γ : Nat)
    (hV : (vecsOf Fs ((gs, k, n, t) :: Gl)).length + 1 ≤ 2 ^ v) (hP : prodN (vecsOf Fs ((gs, k, n, t) :: Gl)) ≤ 2 ^ s) (hS : LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) ≤ 2 ^ s)
    (hL : ((gs, k, n, t) :: Gl).length ≤ 2 ^ l) (hg : Gm ≤ 2 ^ g) (hc : J * kk (gAu' K B T E * 2 ^ gWu' K T E) (gWu' K T E) J ≤ 2 ^ c)
    (ha : (gAu' K B T E * 2 ^ gWu' K T E) + 1 ≤ 2 ^ β) (hv : 3 ^ J * (gWu' K T E) + 1 ≤ 2 ^ γ)
    (hx : (3 ^ J * (gWu' K T E) + 1) ^ ((gs, k, n, t) :: Gl).length ≤ 2 ^ x) (hw : 3 ^ J * (gWu' K T E) + 2 ≤ 2 ^ w)
    (hq : (topQ Gl (bdOf E ((gs, k, n, t) :: Gl)) k (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl)))) ≤ 2 ^ q')
    (hN : (DNfun2 (layT ((gs, k, n, t) :: Gl) []) (bdOf E ((gs, k, n, t) :: Gl)) 1
      (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))))).2 ≤ 2 ^ m) :
        (lfC gs k n t Gl (bdOf E ((gs, k, n, t) :: Gl)) w0 (vecsOf Fs ((gs, k, n, t) :: Gl))).2 ≤
      2 ^ ((1 + v + s) + (s + l + g + c + β * 3 ^ J * 2 ^ (γ * ((gs, k, n, t) :: Gl).length) + x + w + 3) +
        (s + β * 3 ^ J * 2 ^ (γ * ((gs, k, n, t) :: Gl).length)) + (q' + 3 + s + m) + 3) :=
  Nat.le_trans (lf_closed K B T E J Gm Fs gs k n t Gl w0 hS0 hK hR hV0 hJ)
    (rhs_bits _ _ _ _ _ _ _ _ _ _ _ v s l g c _ x w q' m hV hP hS hL hg hc
      (ux_bits _ _ J _ β γ ha hv) hx hw hq hN)

end LibAccFieldCost45

#print axioms LibAccFieldCost45.lf_bits
