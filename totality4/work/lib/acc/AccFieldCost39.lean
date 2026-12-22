/-
  lib/acc/AccFieldCost39.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F39: the norm bound Nn
  of the table (the norm component of DNfun2 over the layers, = nF by AccFieldCost38) has bit length at most A^Km,
      depth Nn ≤ (cC K E ((R + 1)·d) · depth B)^kKm ((R + 1)·d)                                  (nn_le)
  under the hypotheses of acc_sym_closed_mF: mixed_bound bounds depth (sqNat (K+1) (depth2 Nn)·(S·Nn)) and Nn is at most
  that product. So the level bound J = depth2 nF of the closed cost forms is at most depth (A^Km)-sized.
    nn_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost38

namespace LibAccFieldCost39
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD LibAccSymClosedMD

/-- **The norm bound of the table is below the table bound.** -/
theorem nn_le (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd K B d E : Nat)
    (hR : ps.length ≤ R) (hcf : ModsOK (CertP ps fac) f)
    (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K)
    (hB1 : 1 ≤ B) (hn : n ≤ B) (hsz : (R + 1) * szA f ≤ 2 * B)
    (hd : dpA f ≤ d) (hE : maxEF fac f ≤ E) (Lm e : Nat) (hL : (R + 1) * dpA f = Lm + 1) (he : e + 1 = depth (4 * B))
    (Fs : Nat → List (List (List Nat)))
    (hFs : ∀ q, MemN q (kd :: qsUp ps R) → SeedOK e B (tF n R ps fac f Lm) (Fs q) q) :
    depth (DNfun2 (layT (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) [])
      (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1
      (lenS (PF n R ps fac f kd B Lm Fs))).2 ≤ (cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d) := by
  unfold PF tF at *
  have hS : (toSlots n R ps fac f).length ≤ 3 * B := by
    rw [len_toSlots]
    have hw := width_F R ps fac f n (mods_mono _ _ (certP_pieces ps fac R hR) f hcf)
    exact Nat.le_trans (Nat.add_le_add hn (Nat.le_trans hw hsz)) (Nat.le_of_eq (by lib_nat))
  generalize hSl : toSlots n R ps fac f = Sl at hS hFs ⊢
  generalize ht : 3 * depth (2 * (Lm + 1) * Sl.length) = t at hFs ⊢
  have hB1' := b1_glOf Sl R ps kd B t (maxEF fac f) hB1 (Lm + 1)
  have hcnt : lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))) = prodN (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1))) := by
    rw [lenS_cntL, len_prod]
  have hs1 : 1 ≤ lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))) := by
    rw [hcnt]; exact prodN_glOf_pos Sl R ps kd B t e Fs hFs (Lm + 1)
  have hSs : lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))) ≤
      (((K + 1) ^ (e + 1) * (K + 1) ^ (e + 1)) ^ t) ^ (Lm + 1) := by
    rw [hcnt]; exact prodN_glOf_le Sl R ps kd K B t e Fs hFs hKd hKp (Lm + 1)
  have hX : 1 ≤ Eb K t (maxEF fac f) * (depth 5 + depth (8 * B * (K + 1)) + 1) :=
    Nat.mul_le_mul (le_Eb3 K t (maxEF fac f)) (Nat.le_add_left 1 _)
  have hcube := dn_cubeN _ hX (layT (glOf Sl R ps kd B t (Lm + 1)) []) (bdOf (maxEF fac f) (glOf Sl R ps kd B t (Lm + 1)))
    (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1))))) hB1'
    (bx_glOf_m Sl R ps kd K B t (maxEF fac f) hKd hKp (Lm + 1) [])
  have hlenT : (layT (glOf Sl R ps kd B t (Lm + 1)) []).length = Lm + 1 := by
    rw [len_layT, len_glOf]
  rw [hlenT] at hcube
  have hG : Lm + 1 ≤ 2 * ((R + 1) * d) := by
    rw [← hL]; exact Nat.le_trans (Nat.mul_le_mul_left _ hd) (le_mul_l _ 2 (by decide))
  have hmb := mixed_bound K (maxEF fac f) ((R + 1) * d) B Sl.length (Lm + 1) e
    (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))))
    (DNfun2 (layT (glOf Sl R ps kd B t (Lm + 1)) []) (bdOf (maxEF fac f) (glOf Sl R ps kd B t (Lm + 1))) 1
      (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))))).1
    (DNfun2 (layT (glOf Sl R ps kd B t (Lm + 1)) []) (bdOf (maxEF fac f) (glOf Sl R ps kd B t (Lm + 1))) 1
      (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))))).2
    hB1 hS hG he (by rw [ht]; exact hSs) (by rw [ht]; exact hcube.1) (by rw [ht]; exact hcube.2)
  have hA : (cC K (maxEF fac f) ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d) ≤
      (cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d) :=
    pow_le (Nat.mul_le_mul_right _ (cC_mono K _ hE)) _
  have hN := nN_mono (layT (glOf Sl R ps kd B t (Lm + 1)) []) (bdOf (maxEF fac f) (glOf Sl R ps kd B t (Lm + 1))) 1
    (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1))))) hB1' hs1
  have hle : (DNfun2 (layT (glOf Sl R ps kd B t (Lm + 1)) []) (bdOf (maxEF fac f) (glOf Sl R ps kd B t (Lm + 1))) 1
      (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))))).2 ≤
      sqNat (K + 1) (depth2 (DNfun2 (layT (glOf Sl R ps kd B t (Lm + 1)) [])
        (bdOf (maxEF fac f) (glOf Sl R ps kd B t (Lm + 1))) 1 (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))))).2) *
      (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))) *
        (DNfun2 (layT (glOf Sl R ps kd B t (Lm + 1)) []) (bdOf (maxEF fac f) (glOf Sl R ps kd B t (Lm + 1))) 1
          (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))))).2) :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hs1))
      (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (sqNat_pos (Nat.zero_lt_succ K) _)))
  exact Nat.le_trans (LibAccFieldCost38.depth_mono hle) (Nat.le_trans hmb.2 hA)

end LibAccFieldCost39

#print axioms LibAccFieldCost39.nn_le
