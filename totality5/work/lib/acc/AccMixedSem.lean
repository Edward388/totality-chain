/-
  lib/acc/AccMixedSem.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m): an ACC0 formula with
  MOD gates of several primes as one SYM gate over AND gates, with the seeds chosen. With one field of size
  (q+1)^(e+1) ≥ 2^(e+1) ≥ 4B per prime q (AccMixedSeeds.mixed_seeds) and t = 3 · depth (2 G |S|) rounds, every layer of
  the layered circuit has few bad tuples at every input (fewBad_glOf, from AccClosedField.t_choice), its tuples are in
  range (rangeOK_glOf), and AccMixedOut.acc_mixed_out gives, for every x,
      evA x f = xb (majZ #ss (nest ms (#true ANDs of symS at x))) neg      (acc_mixed_sem).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixedSeeds

namespace LibAccMixedSem
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI
  LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort
  LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne
  LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField
  LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer

theorem allPr_mem : ∀ (qs : List Nat) (q : Nat), AllPr qs → MemN q qs → 1 ≤ q ∧ Prime1 q
  | [], _, _, h => nomatch h
  | a :: qs, q, ⟨ha, hr⟩, h =>
    match h with
    | .inl e => by rw [e]; exact ha
    | .inr h' => allPr_mem qs q hr h'

theorem allPr_qsUp (ps : List Nat) (R : Nat) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i)) :
    ∀ r, r ≤ R → AllPr (qsUp ps r)
  | 0, _ => trivial
  | r + 1, h => ⟨hps r h, allPr_qsUp ps R hps r (Nat.le_of_succ_le h)⟩

section
variable (S : List Slot) (R : Nat) (ps : List Nat) (kd B t e : Nat) (F : Nat → List (List (List Nat)))
  (hF : ∀ q, MemN q (kd :: qsUp ps R) → SeedOK e B t (F q) q)

include hF in
theorem rangeOK_glOf : ∀ L, RangeOK F (glOf S R ps kd B t L)
  | 0 => trivial
  | L + 1 => ⟨(hF _ (kAt_mem R ps kd (L + 1))).1, rangeOK_glOf L⟩

include hF in
theorem fewBad_glOf (hP : AllPr (kd :: qsUp ps R)) (hB1 : 1 ≤ B) (hW : AllSl (fun s => s.2.2.length ≤ B) S)
    (h4B : 4 * B ≤ 2 ^ (e + 1)) (G : Nat) (ht : t = 3 * depth (2 * G * S.length)) (v : List Bool) :
    ∀ L, FewBad F v G (glOf S R ps kd B t L)
  | 0 => trivial
  | L + 1 => by
    refine ⟨?_, fewBad_glOf hP hB1 hW h4B G ht v L⟩
    have hq := allPr_mem _ _ hP (kAt_mem R ps kd (L + 1))
    have hS := hF _ (kAt_mem R ps kd (L + 1))
    generalize kAt R ps kd (L + 1) = q at hq hS
    have hb := hS.2.2 (valsG v (glOf S R ps kd B t L)) (layerOf S (L + 1)) (fan_layer S B (L + 1) hB1 hW)
    have e1 : (layerOf S (L + 1)).length = S.length := len_layerAux (L + 1) 0 S
    rw [e1] at hb
    refine ⟨_, hb, ?_⟩
    rw [hS.2.1]
    have hN : 4 * B ≤ (q + 1) ^ (e + 1) := Nat.le_trans h4B (pow_le (Nat.succ_le_succ hq.1) (e + 1))
    have h4 := fw_bound (q + 1) e B (Nat.succ_le_succ hq.1) hN
    have hNN : 1 ≤ (q + 1) ^ (e + 1) * (q + 1) ^ (e + 1) :=
      Nat.mul_le_mul (LibAccClosedArith.one_le_pow (Nat.le_add_left 1 q) _) (LibAccClosedArith.one_le_pow (Nat.le_add_left 1 q) _)
    have htc := t_choice (2 * G * S.length) _ _ h4 hNN
    rw [← ht] at htc
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) htc
    generalize (B * (q + 1) ^ (e + 1) + (q + 1) ^ (e + 1) * (q + 1) ^ e) ^ t = w
    generalize S.length = s
    lib_nat

end

/-- **A mixed-prime ACC0 formula as one SYM gate over AND gates, seeds chosen.** -/
theorem acc_mixed_sem (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B e L : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hcf : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B) (hL : (R + 1) * dpA f = L + 1) (h4B : 4 * B ≤ 2 ^ (e + 1)) :
    ∃ Fs : Nat → List (List (List Nat)),
      (∀ q, MemN q (kd :: qsUp ps R) →
        SeedOK e B (3 * depth (2 * (L + 1) * (toSlots n R ps fac f).length)) (Fs q) q) ∧
      ∀ x, evA x f = xb (majZ (lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B
          (3 * depth (2 * (L + 1) * (toSlots n R ps fac f).length)) (L + 1)))))
        (nest (msOf (glOf (toSlots n R ps fac f) R ps kd B (3 * depth (2 * (L + 1) * (toSlots n R ps fac f).length)) (L + 1))
            (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B
              (3 * depth (2 * (L + 1) * (toSlots n R ps fac f).length)) (L + 1))) 1
            (lenS (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B
              (3 * depth (2 * (L + 1) * (toSlots n R ps fac f).length)) (L + 1))))))
          (Int.ofNat (cntA (nthB (varL n x)) (symS (layerOf (toSlots n R ps fac f) (L + 1)) (kAt R ps kd (L + 1)) B
            (3 * depth (2 * (L + 1) * (toSlots n R ps fac f).length))
            (glOf (toSlots n R ps fac f) R ps kd B (3 * depth (2 * (L + 1) * (toSlots n R ps fac f).length)) L)
            (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B
              (3 * depth (2 * (L + 1) * (toSlots n R ps fac f).length)) (L + 1))) (compF R ps fac f n).2.1
            (prodL' (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B
              (3 * depth (2 * (L + 1) * (toSlots n R ps fac f).length)) (L + 1))))))))) (compF R ps fac f n).2.2 := by
  have hP : AllPr (kd :: qsUp ps R) := ⟨hkd, allPr_qsUp ps R hps R (Nat.le_refl R)⟩
  obtain ⟨Fs, hFs⟩ := mixed_seeds e B (3 * depth (2 * (L + 1) * (toSlots n R ps fac f).length)) _ hP
  have hW : AllSl (fun s => s.2.2.length ≤ B) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hcf))
  refine ⟨Fs, hFs, fun x => ?_⟩
  exact acc_mixed_out n R ps fac f kd B _ L hR hv hcf hkd hps hB hRB hB1 hL Fs
    (rangeOK_glOf _ R ps kd B _ e Fs hFs (L + 1)) _ rfl x
    (fewBad_glOf _ R ps kd B _ e Fs hFs hP hB1 hW h4B (L + 1) rfl _ (L + 1))

end LibAccMixedSem

#print axioms LibAccMixedSem.allPr_mem
#print axioms LibAccMixedSem.allPr_qsUp
#print axioms LibAccMixedSem.rangeOK_glOf
#print axioms LibAccMixedSem.fewBad_glOf
#print axioms LibAccMixedSem.acc_mixed_sem
