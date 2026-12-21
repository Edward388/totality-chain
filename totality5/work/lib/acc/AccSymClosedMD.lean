/-
  lib/acc/AccSymClosedMD.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C2a): the SYM∘AND form
  of an ACC0[m] formula with the AND list and the SYM function as explicit functions. LF/FF are the list and the
  function of AccSymClosedM for given Lm, e and seed function Fs (acc_sym_closed_mF: the proof of acc_sym_closed_m with
  these as parameters); LD/FD take Lm = (R + 1)·dpA f − 1, e = depth (4B) − 1 and Fs = seedD e B t (AccSeedD), so
      acc_sym_closed_mD   evA x f = FD … (cntA (nthB (varL n x)) (LD …)),  FanL … (LD …),  lenL (LD …) < 2^(A^Km)
  with no existential: the constructive form of acc_sym_closed_m.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedD

namespace LibAccSymClosedMD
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD

def tF (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (Lm : Nat) : Nat :=
  3 * depth (2 * (Lm + 1) * (toSlots n R ps fac f).length)

def PF (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat)
    (Fs : Nat → List (List (List Nat))) :=
  prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))

/-- the AND list. -/
def LF (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat)
    (Fs : Nat → List (List (List Nat))) : List (List Nat) :=
  symS (layerOf (toSlots n R ps fac f) (Lm + 1)) (kAt R ps kd (Lm + 1)) B (tF n R ps fac f Lm)
    (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) Lm)
    (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) (compF R ps fac f n).2.1
    (PF n R ps fac f kd B Lm Fs)

/-- the SYM function. -/
def FF (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat)
    (Fs : Nat → List (List (List Nat))) (c : Nat) : Bool :=
  xb (majZ (lenS (PF n R ps fac f kd B Lm Fs))
      (nest (msOf (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))
        (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1
        (lenS (PF n R ps fac f kd B Lm Fs))) (Int.ofNat c))) (compF R ps fac f n).2.2

/-- **acc_sym_closed_m for given Lm, e and seeds.** -/
theorem acc_sym_closed_mF (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd K B d E : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hcf : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K)
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B) (hn : n ≤ B) (hsz : (R + 1) * szA f ≤ 2 * B)
    (hd : dpA f ≤ d) (hE : maxEF fac f ≤ E) (Lm e : Nat) (hL : (R + 1) * dpA f = Lm + 1) (he : e + 1 = depth (4 * B))
    (Fs : Nat → List (List (List Nat)))
    (hFs : ∀ q, MemN q (kd :: qsUp ps R) → SeedOK e B (tF n R ps fac f Lm) (Fs q) q) :
    (∀ x, evA x f = FF n R ps fac f kd B Lm Fs (cntA (nthB (varL n x)) (LF n R ps fac f kd B Lm Fs))) ∧
      FanL ((cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d)) (LF n R ps fac f kd B Lm Fs) ∧
      lenL (LF n R ps fac f kd B Lm Fs) < 2 ^ ((cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d)) := by
  unfold LF FF PF tF at *
  have h4B : 4 * B ≤ 2 ^ (e + 1) := by rw [he]; exact Nat.le_of_lt (depth_spec _)
  have hP : AllPr (kd :: qsUp ps R) := ⟨hkd, LibAccMixedSem.allPr_qsUp ps R hps R (Nat.le_refl R)⟩
  have hW0 : AllSl (fun s => s.2.2.length ≤ B) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hcf))
  have hsem := fun x => acc_mixed_out n R ps fac f kd B (3 * depth (2 * (Lm + 1) * (toSlots n R ps fac f).length)) Lm
    hR hv hcf hkd hps hB hRB hB1 hL Fs
    (LibAccMixedSem.rangeOK_glOf _ R ps kd B (3 * depth (2 * (Lm + 1) * (toSlots n R ps fac f).length)) e Fs hFs (Lm + 1))
    _ rfl x (LibAccMixedSem.fewBad_glOf _ R ps kd B (3 * depth (2 * (Lm + 1) * (toSlots n R ps fac f).length)) e Fs hFs hP
      hB1 hW0 h4B (Lm + 1) rfl _ (Lm + 1))
  -- names
  have hS : (toSlots n R ps fac f).length ≤ 3 * B := by
    rw [len_toSlots]
    have hw := width_F R ps fac f n (mods_mono _ _ (certP_pieces ps fac R hR) f hcf)
    exact Nat.le_trans (Nat.add_le_add hn (Nat.le_trans hw hsz)) (Nat.le_of_eq (by lib_nat))
  generalize hSl : toSlots n R ps fac f = Sl at hS hsem hFs ⊢
  generalize ht : 3 * depth (2 * (Lm + 1) * Sl.length) = t at hFs hsem ⊢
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
  refine ⟨hsem, fan_mono (Nat.le_trans hmb.1 hA) _ hsz2.1, ?_⟩
  exact Nat.lt_of_le_of_lt hsz2.2 (Nat.lt_of_lt_of_le (depth_spec _)
    (pw_le_r (Nat.le_succ 1) (Nat.le_trans hmb.2 hA)))


theorem pred_add (a : Nat) (h : 1 ≤ a) : a - 1 + 1 = a :=
  match a, h with
  | _ + 1, _ => rfl

def LmOf (R d : Nat) : Nat := (R + 1) * d - 1
def eOf (B : Nat) : Nat := depth (4 * B) - 1

/-- the explicit AND list. -/
def LD (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B : Nat) : List (List Nat) :=
  LF n R ps fac f kd B (LmOf R (dpA f)) (seedD (eOf B) B (tF n R ps fac f (LmOf R (dpA f))))

/-- the explicit SYM function. -/
def FD (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B : Nat) : Nat → Bool :=
  FF n R ps fac f kd B (LmOf R (dpA f)) (seedD (eOf B) B (tF n R ps fac f (LmOf R (dpA f))))

/-- **An ACC0[m] formula as one SYM gate over AND gates, both given as functions.** -/
theorem acc_sym_closed_mD (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd K B d E : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hcf : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K)
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B) (hn : n ≤ B) (hsz : (R + 1) * szA f ≤ 2 * B)
    (hd1 : 1 ≤ dpA f) (hd : dpA f ≤ d) (hE : maxEF fac f ≤ E) :
    (∀ x, evA x f = FD n R ps fac f kd B (cntA (nthB (varL n x)) (LD n R ps fac f kd B))) ∧
      FanL ((cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d)) (LD n R ps fac f kd B) ∧
      lenL (LD n R ps fac f kd B) < 2 ^ ((cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d)) := by
  have hf0 : 1 ≤ depth (4 * B) := depth_pos (Nat.le_trans hB1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul B).symm)
    (Nat.mul_le_mul_right B (by decide : 1 ≤ 4))))
  have hL : (R + 1) * dpA f = LmOf R (dpA f) + 1 :=
    (pred_add _ (Nat.le_trans hd1 (le_mul_l (dpA f) (R + 1) (Nat.le_add_left 1 R)))).symm
  have he : eOf B + 1 = depth (4 * B) := pred_add _ hf0
  have hP : AllPr (kd :: qsUp ps R) := ⟨hkd, LibAccMixedSem.allPr_qsUp ps R hps R (Nat.le_refl R)⟩
  exact acc_sym_closed_mF n R ps fac f kd K B d E hR hv hcf hkd hps hKd hKp hB hRB hB1 hn hsz hd hE
    (LmOf R (dpA f)) (eOf B) hL he _ (seeds_ok _ B _ _ hP)

end LibAccSymClosedMD

#print axioms LibAccSymClosedMD.acc_sym_closed_mF
#print axioms LibAccSymClosedMD.pred_add
#print axioms LibAccSymClosedMD.acc_sym_closed_mD
