/-
  lib/acc/AccConvSize.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the
  Beigel–Tarui conversion with sizes. Under the hypotheses of AccFold2.acc_majority_full2, the ACC0 formula f is
  computed at every input by one SYM gate over one list Ts of AND terms with
    every term of length ≤ (DNg L0 Bd 1 S0).1   and   |Ts| ≤ modB L0 Bd 1 S0 · (DNg L0 Bd 1 S0).2,
  where L0 = the side-by-side layers, Bd = bdOf (maxEF fac f) Gl the layer bounds and S0 the number of seeds — the
  shape AllLen K Ts ∧ Ts.length ≤ S of AccNofGoal.Conv.
    bt_fixed_size    the circuit-level statement with the bounds
    conv_acc_size    the formula-level statement
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedSize

namespace LibAccConvSize
open LibMod LibInt LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI
  LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg
  LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2
  LibAccFoldGen LibAccFoldAuto LibAccSeedPar LibAccSeedPar2 LibAccSeedLay LibAccSeedConv LibAccSeedSym LibAccSeedFix
  LibAccConvBT LibAccSeedBd LibAccSeedSize LibAccNatCoef LibAccConvExpand

theorem degLe_topR2 (out : Nat) : ∀ S, degLe 1 (topR2 out S)
  | 0 => trivial
  | S + 1 => ⟨Nat.le_refl 1, degLe_topR2 out S⟩

theorem lastD_le {K : Nat} : ∀ (Ms : List Nat) (M : Nat), AllLe K (M :: Ms) → lastD M Ms ≤ K
  | [], _, h => h.1
  | M' :: Ms, _, h => lastD_le Ms M' h.2

theorem allLen_filt (n K : Nat) : ∀ Ts : List (List Nat), LibAccMagNof.AllLen K Ts → LibAccMagNof.AllLen K (filtT n Ts)
  | [], _ => trivial
  | T :: Ts, h => by
    show LibAccMagNof.AllLen K (cond (allLt n T) (T :: filtT n Ts) (filtT n Ts))
    cases allLt n T with
    | false => exact allLen_filt n K Ts h.2
    | true => exact ⟨h.1, allLen_filt n K Ts h.2⟩

def L0 (Gl : GL) : List LayG := parL2 (shG Gl) (fS [] Gl)

/-- **One SYM over AND terms, with term length and term count bounds.** -/
theorem bt_fixed_size (gs : List LG) (k a b : Nat) (Gl : GL) (hS : StatOK ((gs, k, a, b) :: Gl)) (E : Nat)
    (hG : GLStat E ((gs, k, a, b) :: Gl)) (out : Nat) :
    ∃ (Ts : List (List Nat)) (h : Nat → Bool),
      LibAccMagNof.AllLen (DNg (L0 ((gs, k, a, b) :: Gl)) (bdOf E ((gs, k, a, b) :: Gl)) 1 (nS [] ((gs, k, a, b) :: Gl))).1 Ts ∧
      Ts.length ≤ modB (L0 ((gs, k, a, b) :: Gl)) (bdOf E ((gs, k, a, b) :: Gl)) 1 (nS [] ((gs, k, a, b) :: Gl)) *
        (DNg (L0 ((gs, k, a, b) :: Gl)) (bdOf E ((gs, k, a, b) :: Gl)) 1 (nS [] ((gs, k, a, b) :: Gl))).2 ∧
      ∀ v : List Bool,
      2 * cntP (lbs v ((gs, k, a, b) :: Gl)) (badS (lbs v ((gs, k, a, b) :: Gl))) < totP (lbs v ((gs, k, a, b) :: Gl)) →
      nthB (valsG v ((gs, k, a, b) :: Gl)) out = h (LibAccMagNof.cntT (nthB v) Ts) := by
  have hb : BdG (L0 ((gs, k, a, b) :: Gl)) (bdOf E ((gs, k, a, b) :: Gl)) :=
    bdG_parL2 _ _ _ (fun σ => shape_toG [] _ _) (fun σ => bdG_toG [] _ _ (bdOK_nth [] E _ hG σ))
  have hbd := foldAu_bound (L0 ((gs, k, a, b) :: Gl)) (bdOf E ((gs, k, a, b) :: Gl)) 1 (nS [] ((gs, k, a, b) :: Gl))
    (topR2 out (nS [] ((gs, k, a, b) :: Gl))) hb (degLe_topR2 out _) (Nat.le_of_eq (norm_topR2 out _))
  have hmd := foldAu_mods (L0 ((gs, k, a, b) :: Gl)) (bdOf E ((gs, k, a, b) :: Gl)) 1 (nS [] ((gs, k, a, b) :: Gl))
    (topR2 out (nS [] ((gs, k, a, b) :: Gl))) hb (degLe_topR2 out _) (Nat.le_of_eq (norm_topR2 out _))
  have hA : AllPos (modsQ [] ((gs, k, a, b) :: Gl) out) :=
    allPos_foldAu _ _ (allM2_parL2 _ _ (shM2_shG _ hS))
  have hmd' : AllLe (modB (L0 ((gs, k, a, b) :: Gl)) (bdOf E ((gs, k, a, b) :: Gl)) 1 (nS [] ((gs, k, a, b) :: Gl)))
      (modsQ [] ((gs, k, a, b) :: Gl) out) := hmd
  generalize hq : modsQ [] ((gs, k, a, b) :: Gl) out = ms at hA hmd'
  match ms, hq, hA, hmd' with
  | M :: Ms, hq, hA, hmd' =>
    have hp : 0 < lastD M Ms := lastD_pos Ms M hA
    refine ⟨expand (natP (lastD M Ms) (polQ [] ((gs, k, a, b) :: Gl) out)),
      fun c => majZ (totP (lbs [] ((gs, k, a, b) :: Gl))) (nest (M :: Ms) (Int.ofNat (md (lastD M Ms) c))),
      allLen_expand _ _ (maxT_natP _ _ (degLe_renI _ _ hbd.1)), ?_, fun v hbad => ?_⟩
    · rw [len_expand]
      refine Nat.le_trans (sumA_natP_norm _ hp _) (Nat.mul_le_mul (lastD_le Ms M hmd') ?_)
      show norm (renI _ _) ≤ _
      rw [norm_renI]; exact hbd.2
    · match bt_sym v gs k a b Gl hS out hbad with
      | ⟨M', Ms', e', _, hv⟩ =>
        have e2 : M' :: Ms' = M :: Ms := by rw [← e', ← hq, modsQ_fix]
        injection e2 with e3 e4
        rw [hv, e3, e4, polQ_fix v [], totP_fix v []]

/-- **Beigel–Tarui conversion with sizes, for the chain's ACC0 formulas.** -/
theorem conv_acc_size (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B t : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hc : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B)
    (hs : 2 * ((R + 1) * dpA f) * (toSlots n R ps fac f).length < 2 ^ t) :
    ∃ (h : Nat → Bool) (Ts : List (List Nat)),
      LibAccMagNof.AllLen (DNg (L0 (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))
        (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) 1
        (nS [] (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))).1 Ts ∧
      Ts.length ≤ modB (L0 (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))
        (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) 1
        (nS [] (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) *
        (DNg (L0 (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))
        (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) 1
        (nS [] (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))).2 ∧
      ∀ x : Nat → Bool, evA x f = h (LibAccMagNof.cntT x Ts) := by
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
  have hW : AllSl (fun s => s.2.2.length ≤ B) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hc))
  have hE : ∀ l j p e, j < (toSlots n R ps fac f).length →
      (gateAt l j (nthS (toSlots n R ps fac f) j)).1 = GK.modK p e → e ≤ maxEF fac f := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨_, _, _, _, _, h⟩ => h
  have hGS := glStat_glOf (toSlots n R ps fac f) R ps kd B t (maxEF fac f) hkd hps hB1 hW hE ((R + 1) * dpA f)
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
  generalize glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f) = Gl at hSt hb hv0 hGS
  match Gl, hSt, hb, hv0, hGS with
  | [], _, _, hv0, _ =>
    refine ⟨fun c => xb (Nat.beq c 1) neg, filtT n [[out]], allLen_filt n 1 [[out]] ⟨Nat.le_refl 1, trivial⟩,
      Nat.le_trans (len_filt n [[out]]) (Nat.le_refl 1), fun x => ?_⟩
    rw [hv0 x, ← cnt_filt]
    show xb (nthB (varL n x) out) neg = xb (Nat.beq (0 + cond (nthB (varL n x) out && true) 1 0) 1) neg
    cases nthB (varL n x) out <;> rfl
  | (gs, k, a, b) :: Gl', hSt, hb, hv0, hGS =>
    match bt_fixed_size gs k a b Gl' hSt (maxEF fac f) hGS out with
    | ⟨Ts, h, hL, hN, hf⟩ =>
      refine ⟨fun c => xb (h c) neg, filtT n Ts, allLen_filt n _ Ts hL, Nat.le_trans (len_filt n Ts) hN, fun x => ?_⟩
      rw [hv0 x, hf (varL n x) (hb x), cnt_filt]

end LibAccConvSize

#print axioms LibAccConvSize.degLe_topR2
#print axioms LibAccConvSize.lastD_le
#print axioms LibAccConvSize.allLen_filt
#print axioms LibAccConvSize.bt_fixed_size
#print axioms LibAccConvSize.conv_acc_size
