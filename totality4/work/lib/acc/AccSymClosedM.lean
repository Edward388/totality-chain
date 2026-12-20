/-
  lib/acc/AccSymClosedM.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, B3 for ACC0[m] in closed form):
  an ACC0 formula whose MOD gates use several primes (moduli with prime factors kd + 1 and nthD ps i + 1, all ≤ K + 1)
  as one SYM gate over AND gates of quasi-polynomial size, all choices made inside. For f of depth 1 ≤ dpA f ≤ d,
  fan-in, R, n ≤ B, (R + 1) · szA f ≤ 2B and gate exponents ≤ E there are an AND list L and F with
      evA x f = F (#true ANDs of L at x) for every x,
      every AND of L has fan-in ≤ A^Km and |L| < 2^(A^Km),  A = cC K E g · depth B,  Km = 15 · 9^g + 6,  g = (R + 1) d
  (acc_sym_closed_m). One field of size (q+1)^(e+1), e + 1 = depth (4B), per prime q (AccMixedSem), t = 3 depth (2G|S|).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixedClosedB

namespace LibAccSymClosedM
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

section
variable (S : List Slot) (R : Nat) (ps : List Nat) (kd K B t e : Nat) (Fs : Nat → List (List (List Nat)))
  (hF : ∀ q, MemN q (kd :: qsUp ps R) → SeedOK e B t (Fs q) q)
include hF

theorem prodN_glOf_le (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K) : ∀ L,
    prodN (vecsOf Fs (glOf S R ps kd B t L)) ≤ (((K + 1) ^ (e + 1) * (K + 1) ^ (e + 1)) ^ t) ^ L
  | 0 => Nat.le_refl 1
  | L + 1 => by
    show cntL (Fs (kAt R ps kd (L + 1))) * prodN (vecsOf Fs (glOf S R ps kd B t L)) ≤ _ ^ L * _
    rw [Nat.mul_comm]
    have hq := kAt_le R ps kd K hKd hKp (L + 1)
    rw [(hF _ (kAt_mem R ps kd (L + 1))).2.1]
    exact Nat.mul_le_mul (prodN_glOf_le hKd hKp L)
      (pow_le (Nat.mul_le_mul (pow_le (Nat.succ_le_succ hq) _) (pow_le (Nat.succ_le_succ hq) _)) t)

theorem prodN_glOf_pos : ∀ L, 1 ≤ prodN (vecsOf Fs (glOf S R ps kd B t L))
  | 0 => Nat.le_refl 1
  | L + 1 => by
    show 1 ≤ cntL (Fs (kAt R ps kd (L + 1))) * prodN (vecsOf Fs (glOf S R ps kd B t L))
    rw [(hF _ (kAt_mem R ps kd (L + 1))).2.1]
    exact Nat.mul_le_mul (LibAccClosedArith.one_le_pow (Nat.mul_le_mul (LibAccClosedArith.one_le_pow (Nat.le_add_left 1 _) _)
      (LibAccClosedArith.one_le_pow (Nat.le_add_left 1 _) _)) t) (prodN_glOf_pos L)

end

/-- **An ACC0[m] formula as one SYM gate over AND gates, closed form.** -/
theorem acc_sym_closed_m (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd K B d E : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hcf : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K)
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B) (hn : n ≤ B) (hsz : (R + 1) * szA f ≤ 2 * B)
    (hd1 : 1 ≤ dpA f) (hd : dpA f ≤ d) (hE : maxEF fac f ≤ E) :
    ∃ L : List (List Nat), ∃ F : Nat → Bool,
      (∀ x, evA x f = F (cntA (nthB (varL n x)) L)) ∧
      FanL ((cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d)) L ∧
      lenL L < 2 ^ ((cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d)) := by
  obtain ⟨Lm, hL⟩ : ∃ Lm, (R + 1) * dpA f = Lm + 1 :=
    match Nat.le.dest (Nat.le_trans hd1 (le_mul_l (dpA f) (R + 1) (Nat.le_add_left 1 R))) with
    | ⟨Lm, h⟩ => ⟨Lm, (h.symm.trans (Nat.add_comm 1 Lm))⟩
  have hf0 : 1 ≤ depth (4 * B) := depth_pos (Nat.le_trans hB1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul B).symm)
    (Nat.mul_le_mul_right B (by decide : 1 ≤ 4))))
  obtain ⟨e, he⟩ : ∃ e, e + 1 = depth (4 * B) :=
    match Nat.le.dest hf0 with
    | ⟨e, h⟩ => ⟨e, (Nat.add_comm e 1).trans h⟩
  have h4B : 4 * B ≤ 2 ^ (e + 1) := by rw [he]; exact Nat.le_of_lt (depth_spec _)
  obtain ⟨Fs, hFs, hsem⟩ := acc_mixed_sem n R ps fac f kd B e Lm hR hv hcf hkd hps hB hRB hB1 hL h4B
  -- names
  have hS : (toSlots n R ps fac f).length ≤ 3 * B := by
    rw [len_toSlots]
    have hw := width_F R ps fac f n (mods_mono _ _ (certP_pieces ps fac R hR) f hcf)
    exact Nat.le_trans (Nat.add_le_add hn (Nat.le_trans hw hsz)) (Nat.le_of_eq (by lib_nat))
  generalize hSl : toSlots n R ps fac f = Sl at hS hsem hFs
  generalize ht : 3 * depth (2 * (Lm + 1) * Sl.length) = t at hFs hsem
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
  have hGS := glStat_glOf Sl R ps kd B t (maxEF fac f) hkd hps hB1 hW hE' (Lm + 1)
  have hB1' := b1_glOf Sl R ps kd B t (maxEF fac f) hB1 (Lm + 1)
  have hK := allKle_glOf Sl R ps kd K B t hKd hKp (Lm + 1)
  have hPer := perL_vecsOf Fs _ (rangeOK_glOf Sl R ps kd B t e Fs hFs (Lm + 1))
  have hBd : AllP (fun σ => BdOK (layT (glOf Sl R ps kd B t (Lm + 1)) σ) (bdOf (maxEF fac f) (glOf Sl R ps kd B t (Lm + 1))))
      (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))) :=
    allP_restrict _ _ (allP_prod _ _ hPer) _ (fun σ h => bdOK_gl [] (maxEF fac f) _ σ hGS (inP_perS [] _ σ h))
  have hcnt : lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))) = prodN (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1))) := by
    rw [lenS_cntL, len_prod]
  have hs1 : 1 ≤ lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))) := by
    rw [hcnt]; exact prodN_glOf_pos Sl R ps kd B t e Fs hFs (Lm + 1)
  have hSs : lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))) ≤
      (((K + 1) ^ (e + 1) * (K + 1) ^ (e + 1)) ^ t) ^ (Lm + 1) := by
    rw [hcnt]; exact prodN_glOf_le Sl R ps kd K B t e Fs hFs hKd hKp (Lm + 1)
  have hsz2 := mixed_size (layerOf Sl (Lm + 1)) (kAt R ps kd (Lm + 1)) B t (glOf Sl R ps kd B t Lm)
    (bdOf (maxEF fac f) (glOf Sl R ps kd B t (Lm + 1))) (compF R ps fac f n).2.1
    (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))) (K + 1) hB1' hK hBd hs1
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
  refine ⟨_, fun c => xb (majZ (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))))
      (nest (msOf (glOf Sl R ps kd B t (Lm + 1)) (bdOf (maxEF fac f) (glOf Sl R ps kd B t (Lm + 1))) 1
        (lenS (prodL' (vecsOf Fs (glOf Sl R ps kd B t (Lm + 1)))))) (Int.ofNat c))) (compF R ps fac f n).2.2,
    hsem, fan_mono (Nat.le_trans hmb.1 hA) _ hsz2.1, ?_⟩
  exact Nat.lt_of_le_of_lt hsz2.2 (Nat.lt_of_lt_of_le (depth_spec _)
    (pw_le_r (Nat.le_succ 1) (Nat.le_trans hmb.2 hA)))

end LibAccSymClosedM

#print axioms LibAccSymClosedM.prodN_glOf_le
#print axioms LibAccSymClosedM.prodN_glOf_pos
#print axioms LibAccSymClosedM.acc_sym_closed_m
