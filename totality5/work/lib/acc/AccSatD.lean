/-
  lib/acc/AccSatD.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C2a): the ACC0-SAT table
  decision of AccSatTable/AccSatParam with no existential. LM/FM: the AND list and SYM function of acc_sym_model built
  from the certificate function facF (AccFactorD) and LD/FD (AccSymClosedMD); satL/satF: those of the formula with the
  first k variables absorbed, pruned to the remaining n' variables; satB: the chosen B; satDec n' k M f: one Bool,
      sat_dec   lenL (satL …) < 2^(A^Km)  ∧  ((∃ x false from k + n', evA x f = true) ↔ satDec n' k M f = true),
  A = cC M M g · (depth (M·M + 1) + k + 1 + depth (size + leaves + fan-in + n' + 2)), g = (M·M + 1)(d + 3).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymClosedMD
import lib.acc.AccSatParam

namespace LibAccSatD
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam

/-- the AND list of acc_sym_model, as a function. -/
def LM (n M B : Nat) (f : AF) : List (List Nat) :=
  LD (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) 1 B

/-- the SYM function of acc_sym_model, as a function. -/
def FM (n M B : Nat) (f : AF) : Nat → Bool :=
  FD (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) 1 B

/-- **acc_sym_model with the AND list and SYM function as functions.** -/
theorem acc_sym_modelD (n M d B : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hB : fanA f ≤ B) (hn : n + 1 ≤ B) (hMB : M * M ≤ B) (hsz : (M * M + 1) * (szA f + 1) ≤ 2 * B) :
    (∀ x : Nat → Bool, (∀ i, n ≤ i → x i = false) → evA x f = FM n M B f (cntA x (LM n M B f))) ∧
      FanL ((cC M M ((M * M + 1) * (d + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 1))) (LM n M B f) ∧
      lenL (LM n M B f) < 2 ^ ((cC M M ((M * M + 1) * (d + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 1))) := by
  have hB1 : 1 ≤ B := Nat.le_trans (Nat.le_add_left 1 n) hn
  have hf := facF_ok M
  have hR : (psUp facF M).length ≤ M * M := len_psUp facF M hf M (Nat.le_refl M)
  have hAll := allP_psUp facF M hf M (Nat.le_refl M)
  have hv : VarsOK (n + 1) (wrapA (tr n f)) := vars_wrap _ _ (vars_tr n f)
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
  obtain ⟨hev, hfan, hlen⟩ := acc_sym_closed_mD (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f))
    1 M B (d + 1) M (Nat.le_refl _) hv hcf ⟨Nat.le_refl 1, prime1_one⟩ hps (Nat.le_trans (Nat.le_succ 1) hM) hKp
    hB' (Nat.le_trans hR hMB) hB1 hn hsz' hdw.1 (Nat.le_trans hdw.2 (Nat.succ_le_succ hd)) hE
  have hg : ((psUp facF M).length + 1) * (d + 1) ≤ (M * M + 1) * (d + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hR)
  have hA := bound_mono M M B hB1 hg
  refine ⟨fun x hx => ?_, fan_mono hA _ hfan, Nat.lt_of_lt_of_le hlen (LibAccClosedArith.pw_le_r (Nat.le_succ 1) hA)⟩
  have hx' : ∀ i, n ≤ i → x i = x n := fun i h => (hx i h).trans (hx n (Nat.le_refl n)).symm
  rw [← ev_tr n x hx' f, ← ev_wrap x (tr n f), hev x]
  exact congrArg _ (cntA_congr _ _ (nthB_varL_all n x hx) _)

/-- the AND list of the table (first k variables absorbed, pruned to n'). -/
def satL (n' k M B : Nat) (f : AF) : List (List Nat) := prune n' (LM n' M B (orRest k f))

/-- the SYM function of the table. -/
def satF (n' k M B : Nat) (f : AF) : Nat → Bool := FM n' M B (orRest k f)

/-- **sat_table with the list and the function given.** -/
theorem sat_tableD (n' k M d B : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hfan : fanA f ≤ B) (h2k : 2 ^ k ≤ B) (hn : n' + 1 ≤ B) (hMB : M * M ≤ B)
    (hsz : (M * M + 1) * (2 ^ k * (szA f + lvA f) + 2) ≤ 2 * B) :
    lenL (satL n' k M B f) < 2 ^ ((cC M M ((M * M + 1) * (d + 2 + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 2 + 1))) ∧
      LibAccZetaTree.AllVarsLt n' (satL n' k M B f) ∧
      ((∃ x : Nat → Bool, (∀ i, k + n' ≤ i → x i = false) ∧ evA x f = true) ↔
        anyF (satF n' k M B f) (LibAccZetaTree.zeta (LibAccZetaTree.insL (satL n' k M B f) n')) = true) := by
  obtain ⟨hm1, hs1, hd1, hf1⟩ := orRest_shape k f M hmod
  have hsz' : (M * M + 1) * (szA (orRest k f) + 1) ≤ 2 * B :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hs1)) hsz
  obtain ⟨hev, _, hlen⟩ := acc_sym_modelD n' M (d + 2) B (orRest k f) hM hm1
    (Nat.le_trans hd1 (Nat.add_le_add_right hd 2)) (Nat.le_trans hf1 (max_le' h2k hfan)) hn hMB hsz'
  unfold satL satF
  generalize LM n' M B (orRest k f) = L at hev hlen ⊢
  generalize FM n' M B (orRest k f) = F at hev ⊢
  refine ⟨Nat.lt_of_le_of_lt (len_prune n' L) hlen, allVars_prune n' L, ?_⟩
  have hT := LibAccZetaTree.full_zeta n' _ (LibAccZetaTree.full_insL n' (prune n' L))
  refine (sat_orRest k n' f).trans ⟨fun ⟨y, hy, hf⟩ => ?_, fun h => ?_⟩
  · refine (anyF_spec F n' _ hT 0).2 ⟨y, ?_⟩
    rw [LibAccZetaTree.eval_all n' _ (allVars_prune n' L) y, cnt_prune n' y hy L, ← hev y hy]
    exact hf
  · obtain ⟨y, hy⟩ := (anyF_spec F n' _ hT 0).1 h
    refine ⟨cut y n', fun i hi => cut_false y n' i hi, ?_⟩
    have e1 : varsFrom y 0 n' = varsFrom (cut y n') 0 n' :=
      varsFrom_congr y _ n' 0 (fun j _ h2 => (cut_eq y n' j (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (Nat.zero_add n')))).symm)
    rw [e1, LibAccZetaTree.eval_all n' _ (allVars_prune n' L) _, cnt_prune n' _ (fun i hi => cut_false y n' i hi) L] at hy
    rw [hev _ (fun i hi => cut_false y n' i hi)]
    exact hy

/-- the chosen B. -/
def satB (n' k M : Nat) (f : AF) : Nat := (M * M + 1) * 2 ^ k * (szA f + lvA f + fanA f + n' + 2)

/-- **The ACC0-SAT decision.** -/
def satDec (n' k M : Nat) (f : AF) : Bool :=
  anyF (satF n' k M (satB n' k M f) f) (LibAccZetaTree.zeta (LibAccZetaTree.insL (satL n' k M (satB n' k M f) f) n'))

/-- **The decision procedure: the satisfiability of f is satDec.** -/
theorem sat_dec (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    lenL (satL n' k M (satB n' k M f) f) < 2 ^ ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) ∧
      ((∃ x : Nat → Bool, (∀ i, k + n' ≤ i → x i = false) ∧ evA x f = true) ↔ satDec n' k M f = true) := by
  unfold satDec satB
  generalize hS : szA f + lvA f + fanA f + n' + 2 = S
  have hS1 : 1 ≤ S := by rw [← hS]; exact Nat.le_add_left 1 _
  have hM1 : 1 ≤ M * M + 1 := Nat.le_add_left 1 _
  have hP := one_le_two_pow k
  have hB1 : S ≤ (M * M + 1) * 2 ^ k * S :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul S).symm) (Nat.mul_le_mul_right S (Nat.mul_le_mul hM1 hP))
  have hfan : fanA f ≤ (M * M + 1) * 2 ^ k * S := by
    refine Nat.le_trans ?_ hB1; rw [← hS]
    exact Nat.le_trans (Nat.le_add_left _ (szA f + lvA f)) (Nat.le_trans (Nat.le_add_right _ n') (Nat.le_add_right _ 2))
  have h2k : 2 ^ k ≤ (M * M + 1) * 2 ^ k * S :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hM1))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hS1))
  have hn : n' + 1 ≤ (M * M + 1) * 2 ^ k * S := by
    refine Nat.le_trans ?_ hB1; rw [← hS]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left n' _) 1) (Nat.add_le_add_left (by decide : 1 ≤ 2) _)
  have hMB : M * M ≤ (M * M + 1) * 2 ^ k * S :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hP))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hS1)))
  have hsz : (M * M + 1) * (2 ^ k * (szA f + lvA f) + 2) ≤ 2 * ((M * M + 1) * 2 ^ k * S) := by
    have e1 : 2 ^ k * (szA f + lvA f) + 2 ≤ 2 * (2 ^ k * S) := by
      rw [← hS]
      generalize 2 ^ k = q at hP
      generalize szA f + lvA f = a
      have : q * a + 2 ≤ q * a + q * 2 := Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.one_mul 2).symm) (Nat.mul_le_mul_right 2 hP)) _
      refine Nat.le_trans this ?_
      have e2 : q * a + q * 2 ≤ q * (a + fanA f + n' + 2) := by
        refine Nat.le_trans (Nat.le_of_eq (by lib_nat : q * a + q * 2 = q * (a + 2))) (Nat.mul_le_mul_left q ?_)
        exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right a (fanA f)) (Nat.le_add_right _ n')) 2
      refine Nat.le_trans e2 ?_
      generalize q * (a + fanA f + n' + 2) = y
      exact Nat.le_trans (Nat.le_add_left y y) (Nat.le_of_eq (by lib_nat))
    exact Nat.le_trans (Nat.mul_le_mul_left _ e1) (Nat.le_of_eq (by lib_nat))
  obtain ⟨hlen, _, hiff⟩ := sat_tableD n' k M d ((M * M + 1) * 2 ^ k * S) f hM hmod hd hfan h2k hn hMB hsz
  have hdB : depth ((M * M + 1) * 2 ^ k * S) ≤ depth (M * M + 1) + (k + 1) + depth S :=
    Nat.le_trans (LibAccClosedBound.depth_mul _ _)
      (Nat.add_le_add_right (Nat.le_trans (LibAccClosedBound.depth_mul _ _) (Nat.add_le_add_left (depth_two_pow k) _)) _)
  exact ⟨Nat.lt_of_lt_of_le hlen (LibAccClosedArith.pw_le_r (Nat.le_succ 1)
    (LibAccFqLayer.pow_le (Nat.mul_le_mul_left _ hdB) _)), hiff⟩


end LibAccSatD

#print axioms LibAccSatD.acc_sym_modelD
#print axioms LibAccSatD.sat_tableD
#print axioms LibAccSatD.sat_dec
