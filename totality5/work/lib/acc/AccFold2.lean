/-
  lib/acc/AccFold2.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 of window 5, answer of 2026-12-19
  10:37 PST): the whole S2 chain with the doubly logarithmic amplification depth j = depth2 N = depth (depth (2N)) of
  AccDepth2 in place of depth (2N). Each folding step then multiplies the degree by 3^j · E ≤ (2 depth (2N) + 1)^2 · E,
  so the degree stays polylogarithmic instead of growing as a tower.
    foldB2, DNfun2, foldB2_bound, foldB2_value, depth_seed2      folding with the small depth
    outS2, top_maj2, acc_majority_full2                          the top majority with the small depth
    depthAux_min, depth_min, depth_mono, DNu2, dnfun2_le         closed recursion D' = D (2 depth (2N) + 1)^2 E,
                                                                 N' = N (5B)^((2 depth (2N) + 1)^2 D)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepth2

namespace LibAccFold2
open LibMod LibInt LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI
  LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg
  LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal

/-- folding with bounds and the small depth (moduli top first). -/
def foldB2 : List Lay → List (Nat × Nat) → Nat → Nat → PolI → PolI × List Nat
  | [], _, _, _, r => (r, [])
  | (gs, k, s) :: T, Bd, D, N, r =>
    ((foldB2 T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)
        (substI (fun i => ampI (depth2 N) (gQ k gs s i)) r)).1,
     sqNat (k + 1) (depth2 N) ::
      (foldB2 T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)
        (substI (fun i => ampI (depth2 N) (gQ k gs s i)) r)).2)

def DNfun2 : List Lay → List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], _, D, N => (D, N)
  | _ :: T, Bd, D, N =>
    DNfun2 T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)

theorem foldB2_bound : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI), BdOK T Bd →
    degLe D r → norm r ≤ N → degLe (DNfun2 T Bd D N).1 (foldB2 T Bd D N r).1 ∧ norm (foldB2 T Bd D N r).1 ≤ (DNfun2 T Bd D N).2
  | [], _, _, _, _, _, hd, hn => ⟨hd, hn⟩
  | (gs, k, s) :: T, Bd, _, N, r, ⟨⟨hB, hQ⟩, hT⟩, hd, hn =>
    foldB2_bound T (tlB Bd) _ _ _ hT
      (degLe_foldI (depth2 N) (gQ k gs s) (fun i => (hQ i).1) r hd)
      (Nat.le_trans (norm_foldI (depth2 N) (gQ k gs s) hB (fun i => (hQ i).2) r hd)
        (Nat.mul_le_mul_right _ hn))

theorem foldB2_value (v : List Bool) : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI),
    GoodT v T → BdOK T Bd → degLe D r → norm r ≤ N →
    evalI r (ptL (valsT v T)) = nest (foldB2 T Bd D N r).2 (evalI (foldB2 T Bd D N r).1 (ptL v))
  | [], _, _, _, _, _, _, _, _ => rfl
  | (gs, k, s) :: T, Bd, D, N, r, ⟨⟨hk, hp, hg⟩, hT⟩, ⟨⟨hB, hQ⟩, hBT⟩, hd, hn => by
    have hm2 : 2 ≤ k + 1 := Nat.succ_le_succ hk
    have hval := gQ_val hk hp gs s (valsT v T) hg
    have h01 : ∀ i, bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsT v T))) = 0 ∨
        bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsT v T))) = 1 := fun i => by
      rw [hval i]; exact ptL_01 _ i
    have hN : 2 * norm r < sqNat (k + 1) (depth2 N) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hn) (fold_depth2 hm2 N)
    have hf := fold_stepI (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm2) (depth2 N) (gQ k gs s)
      (ptL (valsT v T)) h01 r hN
    have hc : evalI r (fun i => bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsT v T)))) =
        evalI r (ptL (evLayer (valsT v T) gs)) := evalI_congr hval r
    have ih := foldB2_value v T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)
      (substI (fun i => ampI (depth2 N) (gQ k gs s i)) r) hT hBT
      (degLe_foldI (depth2 N) (gQ k gs s) (fun i => (hQ i).1) r hd)
      (Nat.le_trans (norm_foldI (depth2 N) (gQ k gs s) hB (fun i => (hQ i).2) r hd)
        (Nat.mul_le_mul_right _ hn))
    show evalI r (ptL (evLayer (valsT v T) gs)) =
      bmod (sqNat (k + 1) (depth2 N))
        (nest (foldB2 T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)
          (substI (fun i => ampI (depth2 N) (gQ k gs s i)) r)).2
          (evalI (foldB2 T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)
            (substI (fun i => ampI (depth2 N) (gQ k gs s i)) r)).1 (ptL v)))
    rw [← hc, ← hf, ih]

/-- **S2 (a) with the small depth.** -/
theorem depth_seed2 (n : Nat) (C : LCo) (T : List Lay) (Bd : List (Nat × Nat)) (hC : C.1 = revL (gatesOf T))
    (hBd : BdOK T Bd) :
    ∃ (P : PolI) (h : Int → Bool), degLe (DNfun2 T Bd 1 1).1 P ∧ norm P ≤ (DNfun2 T Bd 1 1).2 ∧
      ∀ x : Nat → Bool, GoodT (varL n x) T → evLC n C x = xb (h (evalI P (emb n x))) C.2.2 :=
  match foldB2_bound T Bd 1 1 (varI C.2.1) hBd (degLe_varI C.2.1) (norm_varI1 C.2.1) with
  | ⟨hd, hn⟩ =>
    ⟨(foldB2 T Bd 1 1 (varI C.2.1)).1, hOf (foldB2 T Bd 1 1 (varI C.2.1)).2, hd, hn, fun x hG => by
      have h := foldB2_value (varL n x) T Bd 1 1 (varI C.2.1) hG hBd (degLe_varI C.2.1) (norm_varI1 C.2.1)
      rw [evalI_varI] at h
      unfold hOf emb
      rw [← h]
      show xb (nthB (evLayers (varL n x) C.1) C.2.1) C.2.2 =
        xb (readB (Int.ofNat (bv (nthB (valsT (varL n x) T) C.2.1)))) C.2.2
      rw [readB_vB, hC, evLayers_revL]⟩

/-- the 0/1 output of seed list σ at x, small depth. -/
def outS2 (n : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat × Bool) (x : Nat → Bool) (σ : List (List (List Nat))) : Bool :=
  xb (hOf (foldB2 (layT Gl σ) Bd 1 1 (varI w.1)).2 (evalI (foldB2 (layT Gl σ) Bd 1 1 (varI w.1)).1 (emb n x))) w.2

theorem top_maj2 (n : Nat) (C : LCo) (Gl : GL) (Bd : List (Nat × Nat)) (hC : C.1 = revL (gatesG Gl)) (hS : StatOK Gl)
    (x : Nat → Bool) (hB : ∀ σ, InP (lbs (varL n x) Gl) σ → BdOK (layT Gl σ) Bd)
    (hbad : 2 * cntP (lbs (varL n x) Gl) (badS (lbs (varL n x) Gl)) < totP (lbs (varL n x) Gl)) :
    evLC n C x = majZ (totP (lbs (varL n x) Gl))
      (Int.ofNat (cntP (lbs (varL n x) Gl) (fun σ => bv (outS2 n Gl Bd C.2 x σ)))) := by
  refine (top_maj_gen (lbs (varL n x) Gl) (outS2 n Gl Bd C.2 x) (evLC n C x) hbad (fun σ hσ h0 => ?_)).symm
  have hG := good_of_bad (varL n x) Gl σ hS h0
  have hv := foldB2_value (varL n x) (layT Gl σ) Bd 1 1 (varI C.2.1) hG (hB σ hσ) (degLe_varI C.2.1) (norm_varI1 C.2.1)
  rw [evalI_varI] at hv
  unfold outS2 hOf emb
  rw [← hv]
  show xb (readB (Int.ofNat (bv (nthB (valsT (varL n x) (layT Gl σ)) C.2.1)))) C.2.2 = xb (nthB (evLayers (varL n x) C.1) C.2.1) C.2.2
  rw [readB_vB, hC, ← gatesOf_layT Gl σ, evLayers_revL]

/-- **S1 + S2 with the small depth, all seed conditions discharged.** -/
theorem acc_majority_full2 (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B t : Nat)
    (x : Nat → Bool)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hc : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B)
    (hs : 2 * ((R + 1) * dpA f) * (toSlots n R ps fac f).length < 2 ^ t) :
    evA x f = majZ (totP (lbs (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))))
      (Int.ofNat (cntP (lbs (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))
        (fun σ => bv (outS2 n (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))
          (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))
          (compF R ps fac f n).2 x σ)))) := by
  have hcOK : ModsOK (CertOK ps fac) f := mods_mono _ _ (fun _ h => h.1) f hc
  have hval := layer_value n R ps fac f x hR hv hcOK
  have hPr : PrimeAt (toSlots n R ps fac f) R ps := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨h, i, h1, h2, h3, _⟩ => ⟨h, i, h1, h2, h3⟩
  have hSt := statOK_glOf (toSlots n R ps fac f) R ps kd B t hkd hps hPr ((R + 1) * dpA f)
  have hFS : FanS B (toSlots n R ps fac f) :=
    fanS_app B _ _ (fanS_varSlots B n)
      (fanS_of_allSl B _ (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hc)))
  have hs' : 2 * (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)).length * (toSlots n R ps fac f).length < 2 ^ t := by
    rw [len_glOf]; exact hs
  have hFA := fanAll_glOf (toSlots n R ps fac f) R ps kd B t _ hkd hps hFS hs' ((R + 1) * dpA f)
  have hbad := good_major_le (varL n x) _ hFA
  have hC : (toLC n R ps fac f).1 = revL (gatesG (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) :=
    (revL_glOf _ R ps kd B t _).symm
  have hW : AllSl (fun s => s.2.2.length ≤ B) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hc))
  have hE : ∀ l j p e, j < (toSlots n R ps fac f).length →
      (gateAt l j (nthS (toSlots n R ps fac f) j)).1 = GK.modK p e → e ≤ maxEF fac f := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨_, _, _, _, _, h⟩ => h
  have hG := glStat_glOf (toSlots n R ps fac f) R ps kd B t (maxEF fac f) hkd hps hB1 hW hE ((R + 1) * dpA f)
  have hm := top_maj2 n (toLC n R ps fac f) _ _ hC hSt x (fun σ hσ => bdOK_gl (varL n x) (maxEF fac f) _ σ hG hσ) hbad
  rw [← hval]
  exact hm

theorem ble_false_lt {a b : Nat} (h : Nat.ble a b = false) : b < a :=
  match Nat.lt_or_ge b a with
  | Or.inl h' => h'
  | Or.inr h' => absurd (Nat.ble_eq_true_of_le h') (by rw [h]; exact Bool.false_ne_true)

/-- the search returns at most any j0 ≥ j with B < 2^j0. -/
theorem depthAux_min (B : Nat) : ∀ f j j0, j ≤ j0 → B < 2 ^ j0 → depthAux B f j ≤ j0
  | 0, _, _, hj, _ => hj
  | f + 1, j, j0, hj, hB => by
    show (match Nat.ble (B + 1) (2 ^ j) with | true => j | false => depthAux B f (j + 1)) ≤ j0
    cases h : Nat.ble (B + 1) (2 ^ j) with
    | true => exact hj
    | false =>
      have hlt : 2 ^ j < B + 1 := ble_false_lt h
      have hj' : j + 1 ≤ j0 := match Nat.lt_or_ge j j0 with
        | Or.inl h1 => h1
        | Or.inr h1 =>
          absurd (Nat.lt_of_lt_of_le hB (pow_le_exp' (Nat.le_succ 1) h1)) (Nat.not_lt_of_le (Nat.le_of_lt_succ hlt))
      exact depthAux_min B f (j + 1) j0 hj' hB

theorem depth_min (B j0 : Nat) (h : B < 2 ^ j0) : depth B ≤ j0 := depthAux_min B B 0 j0 (Nat.zero_le j0) h

theorem depth_mono {B B' : Nat} (h : B ≤ B') : depth B ≤ depth B' :=
  depth_min B _ (Nat.lt_of_le_of_lt h (depth_spec B'))

/-- the closed recursion for the small depth. -/
def sqD (N : Nat) : Nat := (2 * depth (2 * N) + 1) * (2 * depth (2 * N) + 1)

def DNu2 : List Lay → List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], _, D, N => (D, N)
  | _ :: T, Bd, D, N => DNu2 T (tlB Bd) (D * (sqD N * (hdB Bd).1)) (N * (5 * (hdB Bd).2) ^ (sqD N * D))

theorem sqD_mono {N N' : Nat} (h : N ≤ N') : sqD N ≤ sqD N' := by
  have h1 : 2 * depth (2 * N) + 1 ≤ 2 * depth (2 * N') + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (depth_mono (Nat.mul_le_mul_left 2 h))) 1
  exact Nat.mul_le_mul h1 h1

/-- **DNfun2 stays below the closed recursion DNu2.** -/
theorem dnfun2_le : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N D' N' : Nat), B1 Bd → D ≤ D' → N ≤ N' →
    (DNfun2 T Bd D N).1 ≤ (DNu2 T Bd D' N').1 ∧ (DNfun2 T Bd D N).2 ≤ (DNu2 T Bd D' N').2
  | [], _, _, _, _, _, _, hD, hN => ⟨hD, hN⟩
  | _ :: T, Bd, D, N, D', N', hB, hD, hN => by
    have h3 : 3 ^ depth2 N ≤ sqD N' := Nat.le_trans (three_depth2 N) (sqD_mono hN)
    have hb : 1 ≤ 5 * (hdB Bd).2 := Nat.le_trans (hdB_two Bd hB) (Nat.le_mul_of_pos_left _ (by decide))
    refine dnfun2_le T (tlB Bd) _ _ _ _ (tlB_B1 Bd hB) ?_ ?_
    · exact Nat.mul_le_mul hD (Nat.mul_le_mul_right _ h3)
    · refine Nat.mul_le_mul hN (Nat.le_trans (aN_pow_le _ _ D) ?_)
      exact le_pow_mono hb (Nat.le_refl _) (Nat.mul_le_mul h3 hD)

end LibAccFold2

#print axioms LibAccFold2.foldB2_bound
#print axioms LibAccFold2.foldB2_value
#print axioms LibAccFold2.depth_seed2
#print axioms LibAccFold2.top_maj2
#print axioms LibAccFold2.acc_majority_full2
#print axioms LibAccFold2.ble_false_lt
#print axioms LibAccFold2.depthAux_min
#print axioms LibAccFold2.depth_min
#print axioms LibAccFold2.depth_mono
#print axioms LibAccFold2.sqD_mono
#print axioms LibAccFold2.dnfun2_le
