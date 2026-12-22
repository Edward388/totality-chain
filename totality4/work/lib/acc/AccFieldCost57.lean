/-
  lib/acc/AccFieldCost57.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F57: the LF build count of
  the actual table under the hypotheses of acc_sym_closed_mF (AccSymClosedMD) and bit bounds only. The structural
  hypotheses of LFC_bits (AccFieldCost47) are discharged on the gate list glOf … (Lm + 1) (glStat_glOf, glK_glOf,
  rangeOK_glOf, allPos_glOf, shJ_glOf; AccFieldCost56), with the level bound J = depth2 nF and Gm = |toSlots|.
    LFC_closed
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost56

namespace LibAccFieldCost57
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI
  LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort
  LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne
  LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField
  LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer
  LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB
  LibAccSymClosedP LibAccMixedSem
  LibAccSymClosedM LibAccSatCostB1 LibAccSatCostB20 LibAccFieldCost37 LibAccFieldCost56 LibAccFieldCost47
  LibAccSymClosedMD LibAccSatCostB19 LibAccFieldCost35 LibAccFieldCost36 LibAccFieldCost33 LibAccFieldCost30
  LibAccSatCostB23 LibAccSatCostB11 LibAccSatCostB12 LibAccSatCostB14 LibAccSatCostB18

/-- **The LF build count of the actual table, bit hypotheses only.** -/
theorem LFC_closed (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd K B : Nat)
    (hR : ps.length ≤ R) (hcf : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K)
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B)
    (Lm e : Nat)
    (Fs : Nat → List (List (List Nat)))
    (hFs : ∀ q, MemN q (kd :: qsUp ps R) → SeedOK e B (tF n R ps fac f Lm) (Fs q) q)
    (v s l g c x w q' m β γ : Nat)
    (hV : (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))).length + 1 ≤ 2 ^ v) (hP : prodN (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) ≤ 2 ^ s) (hS : LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))) ≤ 2 ^ s)
    (hLn : (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)).length ≤ 2 ^ l) (hg : (toSlots n R ps fac f).length ≤ 2 ^ g) (hc : (depth2 (nF (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))))) * kk (gAu' K B (tF n R ps fac f Lm) (maxEF fac f) * 2 ^ gWu' K (tF n R ps fac f Lm) (maxEF fac f)) (gWu' K (tF n R ps fac f Lm) (maxEF fac f)) (depth2 (nF (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))))) ≤ 2 ^ c)
    (ha : (gAu' K B (tF n R ps fac f Lm) (maxEF fac f) * 2 ^ gWu' K (tF n R ps fac f Lm) (maxEF fac f)) + 1 ≤ 2 ^ β) (hv' : 3 ^ (depth2 (nF (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))))) * (gWu' K (tF n R ps fac f Lm) (maxEF fac f)) + 1 ≤ 2 ^ γ)
    (hx : (3 ^ (depth2 (nF (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))))) * (gWu' K (tF n R ps fac f Lm) (maxEF fac f)) + 1) ^ (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)).length ≤ 2 ^ x) (hw : 3 ^ (depth2 (nF (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))))) * (gWu' K (tF n R ps fac f Lm) (maxEF fac f)) + 2 ≤ 2 ^ w)
    (hq : (topQ (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) Lm) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) (kAt R ps kd (Lm + 1)) (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))) ≤ 2 ^ q')
    (hN : (DNfun2 (layT (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) []) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1
      (LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))))).2 ≤ 2 ^ m) :
    (LFC n R ps fac f kd B Lm Fs).2 ≤
      2 ^ ((1 + v + s) + (s + l + g + c + β * 3 ^ (depth2 (nF (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))))) * 2 ^ (γ * (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)).length) + x + w + 3) +
        (s + β * 3 ^ (depth2 (nF (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))))))) * 2 ^ (γ * (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)).length)) + (q' + 3 + s + m) + 3)  := by
  have hW : AllSl (fun s => s.2.2.length ≤ B) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hcf))
  have hcOK : ModsOK (CertOK ps fac) f := mods_mono _ _ (fun _ h => h.1) f hcf
  have hE' : ∀ l j p e', j < (toSlots n R ps fac f).length → (gateAt l j (nthS (toSlots n R ps fac f) j)).1 = GK.modK p e' →
      e' ≤ maxEF fac f :=
    fun l j p e' hj hg =>
      match layer_prime n R ps fac f hR hcOK l j p e' hj hg with
      | ⟨_, _, _, _, _, h⟩ => h
  have hGS := glStat_glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (maxEF fac f) hkd hps hB1 hW hE' (Lm + 1)
  have hK := glK_glOf (toSlots n R ps fac f) R ps kd K B (tF n R ps fac f Lm) hKd hKp (Lm + 1)
  have hRg := LibAccMixedSem.rangeOK_glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) e Fs hFs (Lm + 1)
  have hV0 := allPos_glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) e Fs hFs (Lm + 1)
  have hs1 : 1 ≤ LibAccTopOne.lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))) := by
    rw [lenS_cntL, len_prod]; exact prodN_glOf_pos _ R ps kd B _ e Fs hFs (Lm + 1)
  have hJ := shJ_glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (maxEF fac f) (Lm + 1) _ hB1 hs1
  exact LFC_bits K B (tF n R ps fac f Lm) _ _ n R ps fac f kd B Lm Fs hGS hK hRg hV0 hJ v s l g c x w q' m β γ
    hV hP hS hLn hg hc ha hv' hx hw hq hN

end LibAccFieldCost57

#print axioms LibAccFieldCost57.LFC_closed
