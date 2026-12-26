/-
  lib/acc/AccSatConsts.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step C3 constants; for window 5's
  register decider Pnp2937). The constants of the fold FF of acc_sym_closed_mF, taken out of its proof as statements:
  the bound list is B1, every layer modulus is at most K + 1, the seed count S = lenS PF is between 1 and
  (((K+1)^(e+1))^2)^t)^(Lm+1) (ff_consts; for the SAT instance of AccSatD with kd = 1, K = M, B = satB: sat_consts),
  and depth((K+1)^(2^(depth2 Nn)) · (S · Nn)) <= (cC K E ((R+1) d) · depth B)^(kKm ((R+1) d)) for the fold's Nn
  (ff_depth; model instance with the hypotheses of acc_sym_modelD: model_depth).
    ff_consts, satB_pos, sat_consts, ff_depth, model_depth
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatD
namespace LibAccSatConsts
set_option autoImplicit false
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD LibAccFactor LibAccModelTr LibAccSymModel LibAccRestrict LibAccSatTable LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSatD

/-- **The constants of the fold, for given parameters.** With the seeds condition of acc_sym_closed_mF: the bound list
    is B1, the layer list has all moduli at most K + 1, the seed count S = lenS PF is at least 1 and at most
    (((K+1)^(e+1) (K+1)^(e+1))^t)^(Lm+1). (The hypotheses hB1', hK, hs1, hSs inside acc_sym_closed_mF.) -/
theorem ff_consts (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd K B Lm e : Nat)
    (Fs : Nat → List (List (List Nat)))
    (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K) (hB1 : 1 ≤ B)
    (hFs : ∀ q, MemN q (kd :: qsUp ps R) → SeedOK e B (tF n R ps fac f Lm) (Fs q) q) :
    B1 (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) ∧
    AllKle (K + 1) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) ∧
    1 ≤ lenS (PF n R ps fac f kd B Lm Fs) ∧
    lenS (PF n R ps fac f kd B Lm Fs) ≤ (((K + 1) ^ (e + 1) * (K + 1) ^ (e + 1)) ^ (tF n R ps fac f Lm)) ^ (Lm + 1) := by
  unfold PF
  have hcnt : lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))) =
      prodN (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) := by
    rw [lenS_cntL, len_prod]
  refine ⟨b1_glOf _ R ps kd B _ (maxEF fac f) hB1 (Lm + 1), allKle_glOf _ R ps kd K B _ hKd hKp (Lm + 1), ?_, ?_⟩
  · rw [hcnt]; exact prodN_glOf_pos _ R ps kd B _ e Fs hFs (Lm + 1)
  · rw [hcnt]; exact prodN_glOf_le _ R ps kd K B _ e Fs hFs hKd hKp (Lm + 1)

theorem satB_pos (n' k M : Nat) (f : AF) : 1 ≤ satB n' k M f := by
  unfold satB
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_left 1 _) (LibAccClosedArith.one_le_pow (Nat.le_succ 1) k))
    (Nat.le_add_left 1 _)

/-- **The constants of the SAT instance** (satMs, satS of 5's Pnp2937 are ffMs, ffS with these arguments, by rfl):
    with g = wrapA (tr n' (orRest k f)), R = |psUp facF M|, B = satB n' k M f, Lm = LmOf R (dpA g), e = eOf B and the
    seeds seedD e B t, the bound list is B1, all layer moduli are at most M + 1, and 1 <= S <= the product bound. -/
theorem sat_consts (n' k M : Nat) (f : AF) (hM : 2 ≤ M) :
    B1 (bdOf (maxEF facF (wrapA (tr n' (orRest k f))))
      (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length
        (psUp facF M) 1 (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))
          (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))
        (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))) + 1))) ∧
    AllKle (M + 1) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))))
        (psUp facF M).length (psUp facF M) 1 (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))
          (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))
        (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))) + 1)) ∧
    1 ≤ lenS (PF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 (satB n' k M f)
        (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))
        (seedD (eOf (satB n' k M f)) (satB n' k M f)
          (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))
            (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))))) ∧
    lenS (PF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 (satB n' k M f)
        (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))
        (seedD (eOf (satB n' k M f)) (satB n' k M f)
          (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))
            (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))))) ≤
      (((M + 1) ^ (eOf (satB n' k M f) + 1) * (M + 1) ^ (eOf (satB n' k M f) + 1)) ^
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))
          (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) ^
        (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))) + 1) := by
  have hf := facF_ok M
  have hAll := allP_psUp facF M hf M (Nat.le_refl M)
  have hps : ∀ i, i < (psUp facF M).length → 1 ≤ nthD (psUp facF M) i ∧ Prime1 (nthD (psUp facF M) i) :=
    fun i hi => (allN_nthD _ _ hAll i hi).1
  have hKp : ∀ i, i < (psUp facF M).length → nthD (psUp facF M) i ≤ M :=
    fun i hi => (allN_nthD _ _ hAll i hi).2
  have hP : AllPr (1 :: qsUp (psUp facF M) (psUp facF M).length) :=
    ⟨⟨Nat.le_refl 1, prime1_one⟩, LibAccMixedSem.allPr_qsUp _ _ hps _ (Nat.le_refl _)⟩
  exact ff_consts (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 M (satB n' k M f)
    _ (eOf (satB n' k M f)) _ (Nat.le_trans (Nat.le_succ 1) hM) hKp (satB_pos n' k M f)
    (seeds_ok _ (satB n' k M f) _ _ hP)

/-- **Depth of the modulus bound and the seed count** (the mixed_bound step of acc_sym_closed_mF, without the
    semantics): with Nn = (DNfun2 (layT Gl []) Bd 1 S).2 for the fold of the construction,
    depth ((K+1)^(2^(depth2 Nn)) · (S · Nn)) <= (cC K E ((R+1) d) · depth B)^(kKm ((R+1) d)). -/
theorem ff_depth (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd K B d E : Nat)
    (hR : ps.length ≤ R) (hcf : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K)
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B) (hn : n ≤ B) (hsz : (R + 1) * szA f ≤ 2 * B)
    (hd : dpA f ≤ d) (hE : maxEF fac f ≤ E) (Lm e : Nat) (hL : (R + 1) * dpA f = Lm + 1) (he : e + 1 = depth (4 * B))
    (Fs : Nat → List (List (List Nat)))
    (hFs : ∀ q, MemN q (kd :: qsUp ps R) → SeedOK e B (tF n R ps fac f Lm) (Fs q) q) :
    depth (sqNat (K + 1) (depth2 (DNfun2 (layT (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) [])
        (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1
        (lenS (PF n R ps fac f kd B Lm Fs))).2) *
      (lenS (PF n R ps fac f kd B Lm Fs) * (DNfun2 (layT (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) [])
        (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1
        (lenS (PF n R ps fac f kd B Lm Fs))).2)) ≤
      (cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d) := by
  unfold PF tF at *
  have hS : (toSlots n R ps fac f).length ≤ 3 * B := by
    rw [len_toSlots]
    have hw := width_F R ps fac f n (mods_mono _ _ (certP_pieces ps fac R hR) f hcf)
    exact Nat.le_trans (Nat.add_le_add hn (Nat.le_trans hw hsz)) (Nat.le_of_eq (by lib_nat))
  have hP : AllPr (kd :: qsUp ps R) := ⟨hkd, LibAccMixedSem.allPr_qsUp ps R hps R (Nat.le_refl R)⟩
  generalize hSl : toSlots n R ps fac f = Sl at hS hFs ⊢
  generalize ht : 3 * depth (2 * (Lm + 1) * Sl.length) = t at hFs ⊢
  have hW : AllSl (fun s => s.2.2.length ≤ B) Sl := by
    rw [← hSl]
    exact allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hcf))
  have hcOK : ModsOK (CertOK ps fac) f := mods_mono _ _ (fun _ h => h.1) f hcf
  have hE' : ∀ l j p e', j < Sl.length → (gateAt l j (nthS Sl j)).1 = GK.modK p e' → e' ≤ maxEF fac f := by
    rw [← hSl]
    exact fun l j p e' hj hg =>
      match layer_prime n R ps fac f hR hcOK l j p e' hj hg with
      | ⟨_, _, _, _, _, h⟩ => h
  have hB1' := b1_glOf Sl R ps kd B t (maxEF fac f) hB1 (Lm + 1)
  have hcnt : lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))) = prodN (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1))) := by
    rw [lenS_cntL, len_prod]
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
  exact Nat.le_trans hmb.2 hA

/-- **ff_depth for the model instance** (the hypotheses of acc_sym_modelD; B = satB … satisfies them, as in sat_dec):
    with g = wrapA (tr n f), R = |psUp facF M|, Lm = LmOf R (dpA g), e = eOf B and the seeds seedD e B t. -/
theorem model_depth (n M d B : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hB : fanA f ≤ B) (hn : n + 1 ≤ B) (hMB : M * M ≤ B) (hsz : (M * M + 1) * (szA f + 1) ≤ 2 * B) :
    depth (sqNat (M + 1) (depth2 (DNfun2 (layT (glOf (toSlots (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)))
        (psUp facF M).length (psUp facF M) 1 B
        (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f)))))
        (LmOf (psUp facF M).length (dpA (wrapA (tr n f))) + 1)) [])
        (bdOf (maxEF facF (wrapA (tr n f))) (glOf (toSlots (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)))
          (psUp facF M).length (psUp facF M) 1 B
          (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f)))))
          (LmOf (psUp facF M).length (dpA (wrapA (tr n f))) + 1))) 1
        (lenS (PF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))
          (seedD (eOf B) B (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))))))).2) *
      (lenS (PF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))
          (seedD (eOf B) B (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))))) *
        (DNfun2 (layT (glOf (toSlots (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)))
        (psUp facF M).length (psUp facF M) 1 B
        (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f)))))
        (LmOf (psUp facF M).length (dpA (wrapA (tr n f))) + 1)) [])
        (bdOf (maxEF facF (wrapA (tr n f))) (glOf (toSlots (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)))
          (psUp facF M).length (psUp facF M) 1 B
          (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f)))))
          (LmOf (psUp facF M).length (dpA (wrapA (tr n f))) + 1))) 1
        (lenS (PF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))
          (seedD (eOf B) B (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))))))).2)) ≤
      (cC M M ((M * M + 1) * (d + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 1)) := by
  have hB1 : 1 ≤ B := Nat.le_trans (Nat.le_add_left 1 n) hn
  have hf := facF_ok M
  have hR : (psUp facF M).length ≤ M * M := len_psUp facF M hf M (Nat.le_refl M)
  have hAll := allP_psUp facF M hf M (Nat.le_refl M)
  have hmods := mods_tr n M f hmod
  have hcf : ModsOK (CertP (psUp facF M) facF) (wrapA (tr n f)) :=
    mods_wrap _ _ (mods_mono _ _ (fun m h => certP_up facF M hf m h.1 h.2) _ hmods)
  have hps : ∀ i, i < (psUp facF M).length → 1 ≤ nthD (psUp facF M) i ∧ Prime1 (nthD (psUp facF M) i) :=
    fun i hi => (allN_nthD _ _ hAll i hi).1
  have hKp : ∀ i, i < (psUp facF M).length → nthD (psUp facF M) i ≤ M :=
    fun i hi => (allN_nthD _ _ hAll i hi).2
  have hB' : fanA (wrapA (tr n f)) ≤ B := fan_wrap _ B hB1 (by rw [fan_tr]; exact hB)
  have hsz' : ((psUp facF M).length + 1) * szA (wrapA (tr n f)) ≤ 2 * B := by
    rw [sz_wrap, sz_tr]; exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hR)) hsz
  have hdw := dp_wrap (tr n f)
  rw [dp_tr] at hdw
  have hE : maxEF facF (wrapA (tr n f)) ≤ M :=
    maxEF_wrap facF M _ (maxEF_le facF M (fun m => 1 ≤ m ∧ m ≤ M) (fun m h => facMaxE_le facF M hf m h.1 h.2) _ hmods)
  have hf0 : 1 ≤ depth (4 * B) := depth_pos (Nat.le_trans hB1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul B).symm)
    (Nat.mul_le_mul_right B (by decide : 1 ≤ 4))))
  have hL : ((psUp facF M).length + 1) * dpA (wrapA (tr n f)) = LmOf (psUp facF M).length (dpA (wrapA (tr n f))) + 1 :=
    (pred_add _ (Nat.le_trans hdw.1 (le_mul_l _ ((psUp facF M).length + 1) (Nat.le_add_left 1 _)))).symm
  have he : eOf B + 1 = depth (4 * B) := pred_add _ hf0
  have hP : AllPr (1 :: qsUp (psUp facF M) (psUp facF M).length) :=
    ⟨⟨Nat.le_refl 1, prime1_one⟩, LibAccMixedSem.allPr_qsUp _ _ hps _ (Nat.le_refl _)⟩
  have h1 := ff_depth (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) 1 M B (d + 1) M (Nat.le_refl _) hcf
    ⟨Nat.le_refl 1, prime1_one⟩ hps (Nat.le_trans (Nat.le_succ 1) hM) hKp hB' (Nat.le_trans hR hMB) hB1 hn hsz'
    (Nat.le_trans hdw.2 (Nat.succ_le_succ hd)) hE _ (eOf B) hL he _ (seeds_ok _ B _ _ hP)
  have hg : ((psUp facF M).length + 1) * (d + 1) ≤ (M * M + 1) * (d + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hR)
  exact Nat.le_trans h1 (bound_mono M M B hB1 hg)

end LibAccSatConsts

#print axioms LibAccSatConsts.ff_consts
#print axioms LibAccSatConsts.satB_pos
#print axioms LibAccSatConsts.sat_consts
#print axioms LibAccSatConsts.ff_depth
#print axioms LibAccSatConsts.model_depth
