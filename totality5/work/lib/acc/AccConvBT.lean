/-
  lib/acc/AccConvBT.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the
  Beigel–Tarui conversion, value part, for the ACC0 formulas of the chain. Under the hypotheses of
  AccFold2.acc_majority_full2 (one parameter set for all inputs), there is ONE list of AND terms Ts and ONE function h
  with evA x f = h (number of terms of Ts true at x) for every input x: a SYM gate over AND gates computes f.
    nthB_varL_ge, evT_varL, cnt_filt     terms reading a variable ≥ n are dropped (they are false on varL n x)
    conv_acc        ∃ h Ts, ∀ x, evA x f = h (cntT x Ts)
  The size of Ts (number of terms, term length) is bounded separately.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedFix
import lib.acc.AccNofGoal

namespace LibAccConvBT
open LibMod LibInt LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI
  LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg
  LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSeedFix

theorem nthB_varsFrom_ge (x : Nat → Bool) : ∀ (k i j : Nat), k ≤ j → nthB (varsFrom x i k) j = false
  | 0, _, _, _ => rfl
  | k + 1, _, 0, h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, i, j + 1, h => nthB_varsFrom_ge x k (i + 1) j (Nat.le_of_succ_le_succ h)

def allLt (n : Nat) : List Nat → Bool
  | [] => true
  | i :: T => Nat.blt i n && allLt n T

theorem blt_true {i n : Nat} (h : i < n) : Nat.blt i n = true := Nat.ble_eq_true_of_le h

theorem blt_false {i n : Nat} (h : n ≤ i) : Nat.blt i n = false := by
  cases e : Nat.blt i n with
  | false => rfl
  | true => exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true e) h) (Nat.not_succ_le_self i)

theorem nthB_varL' (n : Nat) (x : Nat → Bool) (i : Nat) : nthB (varL n x) i = (Nat.blt i n && x i) :=
  match Nat.lt_or_ge i n with
  | Or.inl h => by rw [nthB_varL n x i h, blt_true h]; rfl
  | Or.inr h => by rw [blt_false h]; exact nthB_varsFrom_ge x n 0 i h

theorem evT_varL (n : Nat) (x : Nat → Bool) : ∀ T : List Nat,
    LibAccMagNof.evT (nthB (varL n x)) T = (allLt n T && LibAccMagNof.evT x T)
  | [] => rfl
  | i :: T => by
    show (nthB (varL n x) i && LibAccMagNof.evT (nthB (varL n x)) T) = ((Nat.blt i n && allLt n T) && (x i && LibAccMagNof.evT x T))
    rw [nthB_varL', evT_varL n x T]
    cases Nat.blt i n <;> cases allLt n T <;> cases x i <;> rfl

def filtT (n : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | T :: Ts => cond (allLt n T) (T :: filtT n Ts) (filtT n Ts)

theorem cnt_filt (n : Nat) (x : Nat → Bool) : ∀ Ts : List (List Nat),
    LibAccMagNof.cntT (nthB (varL n x)) Ts = LibAccMagNof.cntT x (filtT n Ts)
  | [] => rfl
  | T :: Ts => by
    show LibAccMagNof.cntT (nthB (varL n x)) Ts + cond (LibAccMagNof.evT (nthB (varL n x)) T) 1 0 =
      LibAccMagNof.cntT x (cond (allLt n T) (T :: filtT n Ts) (filtT n Ts))
    rw [evT_varL, cnt_filt n x Ts]
    cases allLt n T with
    | false => rfl
    | true => rfl

theorem len_filt (n : Nat) : ∀ Ts : List (List Nat), (filtT n Ts).length ≤ Ts.length
  | [] => Nat.le_refl 0
  | T :: Ts => by
    show (cond (allLt n T) (T :: filtT n Ts) (filtT n Ts)).length ≤ Ts.length + 1
    cases allLt n T with
    | false => exact Nat.le_succ_of_le (len_filt n Ts)
    | true => exact Nat.succ_le_succ (len_filt n Ts)

theorem valsG_eq (v : List Bool) (Gl : GL) : evLayers v (revL (gatesG Gl)) = valsG v Gl := by
  rw [← gatesOf_layT Gl [], evLayers_revL, valsT_layT]

/-- **Beigel–Tarui, value part: one SYM gate over one list of AND terms computes the ACC0 formula f.** -/
theorem conv_acc (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B t : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hc : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hB : fanA f ≤ B) (hRB : R ≤ B)
    (hs : 2 * ((R + 1) * dpA f) * (toSlots n R ps fac f).length < 2 ^ t) :
    ∃ (h : Nat → Bool) (Ts : List (List Nat)), ∀ x : Nat → Bool, evA x f = h (LibAccMagNof.cntT x Ts) := by
  have hcOK : ModsOK (CertOK ps fac) f := mods_mono _ _ (fun _ h => h.1) f hc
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
  have hC : (toLC n R ps fac f).1 = revL (gatesG (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) :=
    (revL_glOf _ R ps kd B t _).symm
  have hv0 : ∀ x, evA x f = xb (nthB (valsG (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))
      (toLC n R ps fac f).2.1) (toLC n R ps fac f).2.2 := fun x => by
    rw [← layer_value n R ps fac f x hR hv hcOK]
    show xb (nthB (evLayers (varL n x) (toLC n R ps fac f).1) (toLC n R ps fac f).2.1) (toLC n R ps fac f).2.2 = _
    rw [hC, valsG_eq]
  have hb : ∀ x, 2 * cntP (lbs (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))
      (badS (lbs (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))) <
      totP (lbs (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) :=
    fun x => good_major_le (varL n x) _ hFA
  generalize (toLC n R ps fac f).2.1 = out at hv0
  generalize (toLC n R ps fac f).2.2 = neg at hv0
  generalize glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f) = Gl at hSt hb hv0
  match Gl, hSt, hb, hv0 with
  | [], _, _, hv0 =>
    refine ⟨fun c => xb (Nat.beq c 1) neg, filtT n [[out]], fun x => ?_⟩
    rw [hv0 x, ← cnt_filt]
    show xb (nthB (varL n x) out) neg = xb (Nat.beq (0 + cond (nthB (varL n x) out && true) 1 0) 1) neg
    cases nthB (varL n x) out <;> rfl
  | (gs, k, a, b) :: Gl', hSt, hb, hv0 =>
    match bt_fixed gs k a b Gl' hSt out with
    | ⟨Ts, h, hf⟩ =>
      refine ⟨fun c => xb (h c) neg, filtT n Ts, fun x => ?_⟩
      rw [hv0 x, hf (varL n x) (hb x), cnt_filt]

end LibAccConvBT

#print axioms LibAccConvBT.nthB_varsFrom_ge
#print axioms LibAccConvBT.blt_true
#print axioms LibAccConvBT.blt_false
#print axioms LibAccConvBT.nthB_varL'
#print axioms LibAccConvBT.evT_varL
#print axioms LibAccConvBT.cnt_filt
#print axioms LibAccConvBT.len_filt
#print axioms LibAccConvBT.valsG_eq
#print axioms LibAccConvBT.conv_acc
