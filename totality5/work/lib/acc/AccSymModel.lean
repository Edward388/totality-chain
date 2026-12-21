/-
  lib/acc/AccSymModel.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C1): B3 for window 5's
  ACC0 model directly. For a formula f of found/Pnp815 whose MOD gates have moduli at most M (ModLe M f, the definition
  of modLe of found/Pnp827), depth ≤ d, fan-in ≤ B, n + 1 ≤ B, M·M ≤ B and (M·M + 1)(szA f + 1) ≤ 2B, there are an
  AND list L and F with
      evA x f = F (#true ANDs of L at x)   for every x that is false from n on (asg of a list of length n),
      every AND of L has fan-in ≤ A^Km and |L| < 2^(A^Km),
      A = cC M M g · depth B,  Km = 15 · 9^g + 6,  g = (M·M + 1)(d + 1)
  (acc_sym_model). The certificates come from AccFactor, the translation from AccModelTr; the bound is
  acc_sym_closed_m made uniform in the number of primes (bound_mono).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModelTr

namespace LibAccSymModel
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd

theorem prime1_one : Prime1 1 := fun d hd =>
  match d, hd with
  | 0, ⟨c, h⟩ => absurd (h.trans (Nat.zero_mul c)) (by decide)
  | 1, _ => Or.inl rfl
  | 2, _ => Or.inr rfl
  | d + 3, h => absurd (LibPrimePow.le_of_dvd (by decide : 0 < 2) h) (fun h' =>
      Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d)))) h'))))

theorem nthB_varsFrom_ge (x : Nat → Bool) : ∀ (k i j : Nat), k ≤ j → nthB (varsFrom x i k) j = false
  | 0, _, _, _ => rfl
  | k + 1, _, 0, h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, i, j + 1, h => nthB_varsFrom_ge x k (i + 1) j (Nat.le_of_succ_le_succ h)

theorem allT_congr (b b' : Nat → Bool) (h : ∀ i, b i = b' i) : ∀ ms : List Nat, allT b ms = allT b' ms
  | [] => rfl
  | i :: ms => by
    show (b i && allT b ms) = (b' i && allT b' ms)
    rw [h i, allT_congr b b' h ms]

theorem cntA_congr (b b' : Nat → Bool) (h : ∀ i, b i = b' i) : ∀ L : List (List Nat), cntA b L = cntA b' L
  | [] => rfl
  | ms :: L => by
    show (match allT b ms with | true => 1 | false => 0) + cntA b L = (match allT b' ms with | true => 1 | false => 0) + cntA b' L
    rw [allT_congr b b' h ms, cntA_congr b b' h L]

theorem nthB_varL_all (n : Nat) (x : Nat → Bool) (hx : ∀ i, n ≤ i → x i = false) (i : Nat) :
    nthB (varL (n + 1) x) i = x i :=
  match Nat.lt_or_ge i (n + 1) with
  | Or.inl h => nthB_varL (n + 1) x i h
  | Or.inr h => (nthB_varsFrom_ge x (n + 1) 0 i h).trans (hx i (Nat.le_trans (Nat.le_succ n) h)).symm

theorem cC_mono_d (k E : Nat) {g g' : Nat} (h : g ≤ g') : cC k E g ≤ cC k E g' := by
  unfold cC
  have h1 : g + 1 ≤ g' + 1 := Nat.succ_le_succ h
  have h2 : depth (12 * (g + 1)) + 1 ≤ depth (12 * (g' + 1)) + 1 :=
    Nat.succ_le_succ (LibAccClosedBound.depth_mono (Nat.mul_le_mul_left 12 h1))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2)

/-- the bound grows with g. -/
theorem bound_mono (K E B : Nat) (hB : 1 ≤ B) {g g' : Nat} (h : g ≤ g') :
    (cC K E g * depth B) ^ kKm g ≤ (cC K E g' * depth B) ^ kKm g' := by
  have hc : 1 ≤ cC K E g := by
    unfold cC
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 64)
      (Nat.le_add_left 1 (K + 1))) (Nat.le_add_left 1 _)) (Nat.le_add_left 1 g)) (Nat.le_add_left 1 _)) (Nat.le_add_left 1 _)
  have h1 : 1 ≤ cC K E g * depth B := Nat.mul_le_mul hc (LibAccClosedArith.depth_pos hB)
  have hk : kKm g ≤ kKm g' := Nat.add_le_add_right (Nat.mul_le_mul_left 15 (LibAccClosedArith.pw_le_r (by decide : 1 ≤ 9) h)) 6
  exact Nat.le_trans (LibAccClosedArith.pw_le_r h1 hk) (pow_le (Nat.mul_le_mul_right _ (cC_mono_d K E h)) _)

/-- **B3 for the ACC0 model of found/Pnp815.** -/
theorem acc_sym_model (n M d B : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hB : fanA f ≤ B) (hn : n + 1 ≤ B) (hMB : M * M ≤ B) (hsz : (M * M + 1) * (szA f + 1) ≤ 2 * B) :
    ∃ L : List (List Nat), ∃ F : Nat → Bool,
      (∀ x : Nat → Bool, (∀ i, n ≤ i → x i = false) → evA x f = F (cntA x L)) ∧
      FanL ((cC M M ((M * M + 1) * (d + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 1))) L ∧
      lenL L < 2 ^ ((cC M M ((M * M + 1) * (d + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 1))) := by
  have hB1 : 1 ≤ B := Nat.le_trans (Nat.le_add_left 1 n) hn
  obtain ⟨fac, hf⟩ := fac_fun M
  have hR : (psUp fac M).length ≤ M * M := len_psUp fac M hf M (Nat.le_refl M)
  have hAll := allP_psUp fac M hf M (Nat.le_refl M)
  have hv : VarsOK (n + 1) (wrapA (tr n f)) := vars_wrap _ _ (vars_tr n f)
  have hmods := mods_tr n M f hmod
  have hcf : ModsOK (CertP (psUp fac M) fac) (wrapA (tr n f)) :=
    mods_wrap _ _ (mods_mono _ _ (fun m h => certP_up fac M hf m h.1 h.2) _ hmods)
  have hps : ∀ i, i < (psUp fac M).length → 1 ≤ nthD (psUp fac M) i ∧ Prime1 (nthD (psUp fac M) i) :=
    fun i hi => (allN_nthD _ _ hAll i hi).1
  have hKp : ∀ i, i < (psUp fac M).length → nthD (psUp fac M) i ≤ M :=
    fun i hi => (allN_nthD _ _ hAll i hi).2
  have hB' : fanA (wrapA (tr n f)) ≤ B := fan_wrap _ B hB1 (by rw [fan_tr]; exact hB)
  have hsz' : ((psUp fac M).length + 1) * szA (wrapA (tr n f)) ≤ 2 * B := by
    rw [sz_wrap, sz_tr]; exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hR)) hsz
  have hdw := dp_wrap (tr n f)
  rw [dp_tr] at hdw
  have hE : maxEF fac (wrapA (tr n f)) ≤ M :=
    maxEF_wrap fac M _ (maxEF_le fac M (fun m => 1 ≤ m ∧ m ≤ M) (fun m h => facMaxE_le fac M hf m h.1 h.2) _ hmods)
  obtain ⟨L, F, hev, hfan, hlen⟩ := acc_sym_closed_m (n + 1) (psUp fac M).length (psUp fac M) fac (wrapA (tr n f))
    1 M B (d + 1) M (Nat.le_refl _) hv hcf ⟨Nat.le_refl 1, prime1_one⟩ hps (Nat.le_trans (Nat.le_succ 1) hM) hKp
    hB' (Nat.le_trans hR hMB) hB1 hn hsz' hdw.1 (Nat.le_trans hdw.2 (Nat.succ_le_succ hd)) hE
  have hg : ((psUp fac M).length + 1) * (d + 1) ≤ (M * M + 1) * (d + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hR)
  have hA := bound_mono M M B hB1 hg
  refine ⟨L, F, fun x hx => ?_, fan_mono hA _ hfan, Nat.lt_of_lt_of_le hlen (LibAccClosedArith.pw_le_r (Nat.le_succ 1) hA)⟩
  have hx' : ∀ i, n ≤ i → x i = x n := fun i h => (hx i h).trans (hx n (Nat.le_refl n)).symm
  rw [← ev_tr n x hx' f, ← ev_wrap x (tr n f), hev x]
  exact congrArg F (cntA_congr _ _ (nthB_varL_all n x hx) L)

end LibAccSymModel

#print axioms LibAccSymModel.prime1_one
#print axioms LibAccSymModel.nthB_varsFrom_ge
#print axioms LibAccSymModel.allT_congr
#print axioms LibAccSymModel.cntA_congr
#print axioms LibAccSymModel.nthB_varL_all
#print axioms LibAccSymModel.cC_mono_d
#print axioms LibAccSymModel.bound_mono
#print axioms LibAccSymModel.acc_sym_model
