/-
  ym/BoxOpen — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the loss of one box is continuous in β, with an explicit step.
    act_lin     the action is β times the action at β = 1
    shift_pt    E(y + t) ≤ E(d) E(y) + T for |t| ≤ d, E the truncated exponential of even order
    shift       Z(β') ≤ E(a KK) Z(β) + T for |β' − β| ≤ a, KK the number of plaquettes of the box
    shift_le    **Z(β') ≤ c Z(β) in the limit, for c (1 − a KK) ≥ 1**
    box_open    **a loss at most 1.01 at β' is a loss at most 1.017 at every β with |β − β'| ≤ a, if a KK ≤ 1/1000 on the half and on
                the full box**
    close_open  the set of β at which some box closes is open
  This is ym/RateLoc.RateLoc for one box: the step a is of the size of 1/(plaquettes), hence of 16^(−k) on the box k.  What is open
  is a step that does not shrink in this way.  Only |action| ≤ β · (plaquettes) is used, nothing about the group beyond that.
  Lean 4 core only, no axioms.
-/
import ym.RateLoc

namespace BoxOpen

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer LatKer BoxKer StepAct TrunProd TrBox LimLe GSeq
open TwistBox (St YL)
open RadMom (ab ab_nn ab_le)
open ExpProdE (expR)
open ExpRat (cfQ)
open GBox
open YMChain (Pos)
open RpLim (TT err_small)
open TwoUp (ee sp ev_nn)
open StartSmall (KK kk_nn ba_kk ss_sc ex_up)
open FluxSwap (PF)
open ClosedStep (F0 cm sq cm_mono cm_le pf_nb le_cg)
open ClosedCyc (l le_dec)
open BoxDbl (b2 b2_nn bd_const)
open LossFall (Ls fq fq_big)
open LossSplit (hq hq_big)

theorem act_lin (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → TwistGap.H4 Q) : Act s σ β u = ratR.mul β (Act s σ ratR.one u) :=
  ss_sc β _ _ (fun z => ss_sc β _ _ (fun p => by
    show ratR.mul (ratR.mul β (σ z p)) (pl s u z p.1 p.2) = ratR.mul β (ratR.mul (ratR.mul ratR.one (σ z p)) (pl s u z p.1 p.2))
    generalize σ z p = x
    generalize pl s u z p.1 p.2 = y
    lib_ring) _) _

/-- **the truncated exponential at a shifted point** -/
theorem shift_pt (b d y t : Q) (hy : ab ratR ratO y b) (ht : ab ratR ratO t b) (hd : ab ratR ratO t d) (m : Nat) :
    ratO.le (ee (2 * m + 2) (ratR.add y t)) (ratR.add (ratR.mul (ee (2 * m + 2) d) (ee (2 * m + 2) y)) (TT b (2 * m + 2))) := by
  have p := UVRec.to_sub ratR ratO _ _ (sp b y t hy ht (2 * m + 2)).2
  have g : ratO.le (ee (2 * m + 2) t) (ee (2 * m + 2) d) := (ab_exp (2 * m + 2) t d hd).1
  have n := ratO.mul_nonneg _ _ (ev_nn y m) (UVRec.to_sub ratR ratO _ _ g)
  refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ p n) ?_
  generalize ee (2 * m + 2) (ratR.add y t) = e1
  generalize ee (2 * m + 2) y = e2
  generalize ee (2 * m + 2) t = e3
  generalize ee (2 * m + 2) d = e4
  generalize TT b (2 * m + 2) = T
  lib_ring

/-- the bound used for the error -/
def bb (s : St) (β a : Q) : Q := ratR.add (ratR.mul β (KK s)) (ratR.mul a (KK s))

theorem one_K (K : Q) : ratR.mul ratR.one K = K := by lib_ring

/-- the comparison at one configuration, for numbers -/
theorem act_pt (A K β β' a : Q) (hβ : ratO.le ratR.zero β) (ha : ratO.le ratR.zero a) (K0 : ratO.le ratR.zero K) (h : ab ratR ratO (ratR.add β' (ratR.neg β)) a)
    (w : ab ratR ratO A K) (m : Nat) : ratO.le (ee (2 * m + 2) (ratR.mul β' A))
      (ratR.add (ratR.mul (ee (2 * m + 2) (ratR.mul a K)) (ee (2 * m + 2) (ratR.mul β A))) (TT (ratR.add (ratR.mul β K) (ratR.mul a K)) (2 * m + 2))) := by
  have q1 := ratO.mul_nonneg _ _ hβ K0
  have q2 := ratO.mul_nonneg _ _ ha K0
  have y1 : ab ratR ratO (ratR.mul β A) (ratR.mul β K) := TrunProd.ab_mul2 _ _ _ _ (TrunProd.ab_self β hβ) w
  have t1 : ab ratR ratO (ratR.mul (ratR.add β' (ratR.neg β)) A) (ratR.mul a K) := TrunProd.ab_mul2 _ _ _ _ h w
  have z := shift_pt (ratR.add (ratR.mul β K) (ratR.mul a K)) (ratR.mul a K) _ _ (ab_le ratR ratO _ _ _ y1 (StartSmall.le_l _ _ q2)) (ab_le ratR ratO _ _ _ t1 (StartSmall.le_r _ _ q1)) t1 m
  have e : ratR.add (ratR.mul β A) (ratR.mul (ratR.add β' (ratR.neg β)) A) = ratR.mul β' A := by lib_ring
  rw [e] at z
  exact z

/-- the integrand -/
def Fz (s : St) (β : Q) (m : Nat) : MP := mpMul (mpC (cfQ (od m))) (Eh (YL 2 β (Lg s (TwistBox.sg F0))) (od m))

theorem pf_int (s : St) (β : Q) (m : Nat) : PF s F0 β m = integN SU2 haarSU2 (nG s) (Fz s β m) := zn_int s (TwistBox.sg F0) β m

theorem fz_val (s : St) (β : Q) (m : Nat) (c : Cf) (hc : c.length = nG s) (uc : UC c) :
    evC SU2.N (Fz s β m) c = ee (2 * m + 2) (ratR.mul β (Act s (TwistBox.sg F0) ratR.one (fun z μ => UnitAct.lq c (ix s z μ)))) := by
  unfold Fz
  rw [TrBox.ev_sc, zg_val s _ β (od m) c hc uc, e_norm, act_lin s _ β]
  rfl

theorem act_one (s : St) (c : Cf) (uc : UC c) : ab ratR ratO (Act s (TwistBox.sg F0) ratR.one (fun z μ => UnitAct.lq c (ix s z μ))) (KK s) := by
  have w := act_ab s (TwistBox.sg F0) BandZero.s0_ab ratR.one one_nn (fun z μ => UnitAct.lq c (ix s z μ)) (fun z μ => UnitAct.lq_un c _ uc)
  rw [ba_kk, one_K] at w
  exact w

/-- **one box at two values of β** -/
theorem shift (s : St) (β β' a : Q) (hβ : ratO.le ratR.zero β) (ha : ratO.le ratR.zero a) (h : ab ratR ratO (ratR.add β' (ratR.neg β)) a) (m : Nat) :
    ratO.le (PF s F0 β' m) (ratR.add (ratR.mul (ee (2 * m + 2) (ratR.mul a (KK s))) (PF s F0 β m)) (TT (bb s β a) (2 * m + 2))) := by
  rw [pf_int s β' m, pf_int s β m]
  have r := int_le_add (nG s) (Fz s β' m) (mpScale (ee (2 * m + 2) (ratR.mul a (KK s))) [] (Fz s β m)) (TT (bb s β a) (2 * m + 2)) (fun c hc uc => by
    rw [HaarGenE.evC_scale0 SU2, fz_val s β' m c hc uc, fz_val s β m c hc uc]
    exact act_pt _ (KK s) β β' a hβ ha (kk_nn s) h (act_one s c uc) m)
  rw [HaarGenS.integN_scale] at r
  exact r

/-- **in the limit** -/
theorem shift_le (s : St) (hs : Big s) (β β' a c : Q) (hβ : ratO.le ratR.zero β) (ha : ratO.le ratR.zero a) (h : ab ratR ratO (ratR.add β' (ratR.neg β)) a)
    (c0 : ratO.le ratR.zero c) (hc : ratO.le ratR.one (ratR.mul c (ratR.add ratR.one (ratR.neg (ratR.mul a (KK s)))))) :
    Le (PF s F0 β') (cm c (PF s F0 β)) := fun δ hδ => by
  have K0 := kk_nn s
  have q2 := ratO.mul_nonneg _ _ ha K0
  have B0 : ratO.le ratR.zero (bb s β a) := LimLe.add_nn _ _ (ratO.mul_nonneg _ _ hβ K0) q2
  obtain ⟨N0, h0⟩ := err_small (bb s β a) δ (LimLe.to_nn _ B0) (LimLe.to_nn _ hδ.1) hδ.2
  refine ⟨N0, fun i => ?_⟩
  have o : od (N0 + i) = N0 + (N0 + i + i + 2) := by
    show 2 * (N0 + i) + 2 = _
    lib_nat
  have t : ratO.le (TT (bb s β a) (od (N0 + i))) δ := by
    rw [o]
    exact h0 _
  have r := UVRec.to_sub ratR ratO _ _ (shift s β β' a hβ ha h (N0 + i))
  change ratO.le ratR.zero (ratR.add (ratR.add (ratR.mul (ee (od (N0 + i)) (ratR.mul a (KK s))) (PF s F0 β (N0 + i))) (TT (bb s β a) (od (N0 + i)))) (ratR.neg (PF s F0 β' (N0 + i)))) at r
  have z := (pf_nb s hs F0 β hβ).nn (N0 + i)
  have u := UVRec.to_sub ratR ratO _ _ (ex_up (ratR.mul a (KK s)) q2 (od (N0 + i)))
  have E0 : ratO.le ratR.zero (ee (od (N0 + i)) (ratR.mul a (KK s))) := ExpProdTail.expR_nn ratR ratO cfQ one_nn ExpRat.cfQ_nn _ _ q2
  change ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (ratR.mul _ (ee (od (N0 + i)) (ratR.mul a (KK s)))))) at u
  have t' := UVRec.to_sub ratR ratO _ _ t
  have c1 := ratO.mul_nonneg _ _ (LimLe.add_nn _ _ (ratO.mul_nonneg _ _ c0 u) (ratO.mul_nonneg _ _ E0 (UVRec.to_sub ratR ratO _ _ hc))) z
  refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ r t') c1) ?_
  show ratR.add (ratR.add (ratR.mul c (PF s F0 β (N0 + i))) δ) (ratR.neg (PF s F0 β' (N0 + i))) = _
  generalize PF s F0 β (N0 + i) = x
  generalize PF s F0 β' (N0 + i) = y
  generalize TT (bb s β a) (od (N0 + i)) = T
  generalize ee (od (N0 + i)) (ratR.mul a (KK s)) = E
  generalize ratR.mul a (KK s) = d
  lib_ring

theorem c0 : ratO.le ratR.zero (l 10011) := le_dec .z (.l 10011) (by decide +kernel)

theorem room (d : Q) (h : ratO.le d (l 10)) : ratO.le ratR.one (ratR.mul (l 10011) (ratR.add ratR.one (ratR.neg d))) := by
  have a := ratO.mul_nonneg _ _ c0 (UVRec.to_sub ratR ratO _ _ h)
  have b := UVRec.to_sub ratR ratO _ _ (le_dec (.add .o (.mul (.l 10011) (.l 10))) (.l 10011) (by decide +kernel))
  change ratO.le ratR.zero (ratR.add (l 10011) (ratR.neg (ratR.add ratR.one (ratR.mul (l 10011) (l 10))))) at b
  refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ a b) ?_
  generalize l 10011 = c
  generalize l 10 = e
  lib_ring

theorem ab_sym (x y a : Q) (h : ab ratR ratO (ratR.add x (ratR.neg y)) a) : ab ratR ratO (ratR.add y (ratR.neg x)) a := by
  have t := TrBox.ab_neg _ _ h
  rw [show ratR.neg (ratR.add x (ratR.neg y)) = ratR.add y (ratR.neg x) by lib_ring] at t
  exact t

/-- **a closed box stays closed on an explicit interval** -/
theorem box_open (g g' a : Q) (k : Nat) (hg : ratO.le ratR.zero g) (hg' : ratO.le ratR.zero g') (ha : ratO.le ratR.zero a)
    (h : ab ratR ratO (ratR.add (b2 g) (ratR.neg (b2 g'))) a) (h1 : ratO.le (ratR.mul a (KK (hq k))) (l 10)) (h2 : ratO.le (ratR.mul a (KK (fq k))) (l 10))
    (f : Ls g' k (l 10100)) : Ls g k (l 10170) := by
  have H := pf_nb _ (hq_big k) F0 (b2 g) (b2_nn g hg)
  have H' := pf_nb _ (hq_big k) F0 (b2 g') (b2_nn g' hg')
  have S := pf_nb _ (fq_big k) F0 (b2 g) (b2_nn g hg)
  have x := shift_le (hq k) (hq_big k) (b2 g') (b2 g) a (l 10011) (b2_nn g' hg') ha h c0 (room _ h1)
  have y := shift_le (fq k) (fq_big k) (b2 g) (b2 g') a (l 10011) (b2_nn g hg) ha (ab_sym _ _ _ h) c0 (room _ h2)
  have p := LossLim.sq_mono _ _ H.bd (LimLe.bd_mul _ _ (bd_const _) H'.bd) (le_of _ _ H.nn) x
  have cc := ratO.mul_nonneg _ _ c0 c0
  have q := cm_le (ratR.mul (l 10011) (l 10011)) cc _ _ f
  have c1 : ratO.le ratR.zero (l 10100) := le_dec .z (.l 10100) (by decide +kernel)
  have r := cm_le (ratR.mul (ratR.mul (l 10011) (l 10011)) (l 10100)) (ratO.mul_nonneg _ _ cc c1) _ _ y
  have w : ratO.le (ratR.mul (ratR.mul (ratR.mul (l 10011) (l 10011)) (l 10100)) (l 10011)) (l 10170) :=
    le_dec (.mul (.mul (.mul (.l 10011) (.l 10011)) (.l 10100)) (.l 10011)) (.l 10170) (by decide +kernel)
  unfold Ls
  refine le_tran _ _ _ p (le_tran _ _ _ (le_cg _ _ _ _ (fun m => (ClosedStep.sq_cm (l 10011) (PF (hq k) F0 (b2 g')) m).symm) (fun m => ClosedStep.cm_cm _ _ _ m) q)
    (le_tran _ _ _ (le_cg _ _ _ _ (fun _ => rfl) (fun m => ClosedStep.cm_cm _ _ _ m) r) (cm_mono _ _ w _ S)))

/-- **closing is an open condition in β** -/
theorem close_open (g : Q) (hg : ratO.le ratR.zero g) (j : Nat) (f : Ls g j (l 10170)) :
    ∃ a, Pos ratR ratO a ∧ ∀ g1, ratO.le ratR.zero g1 → ab ratR ratO (ratR.add (b2 g1) (ratR.neg (b2 g))) a → Ls g1 (j + 8) (l 10170) := by
  have k1 := kk_nn (hq (j + 8))
  have k2 := kk_nn (fq (j + 8))
  have p10 : Pos ratR ratO (l 10) := StartSmall.pos_of (l 10) (l 10000000) (le_dec .z (.l 10) (by decide +kernel)) (le_dec .o (.mul (.l 10000000) (.l 10)) (by decide +kernel))
  obtain ⟨a, ha, e⟩ := LimLe.part (ratR.add ratR.one (ratR.add (KK (hq (j + 8))) (KK (fq (j + 8))))) (l 10) (pos_add _ _ one_pos (LimLe.add_nn _ _ k1 k2)) p10
  refine ⟨a, ha, fun g1 h1 h => box_open g1 g a (j + 8) h1 hg ha.1 h ?_ ?_ (BandReach.late_ls g hg j f (j + 7) (Nat.le_refl _))⟩
  · rw [← e]
    refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ ha.1 (ratO.mul_nonneg _ _ ha.1 k2)) ?_
    generalize KK (hq (j + 8)) = x
    generalize KK (fq (j + 8)) = y
    lib_ring
  · rw [← e]
    refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ ha.1 (ratO.mul_nonneg _ _ ha.1 k1)) ?_
    generalize KK (hq (j + 8)) = x
    generalize KK (fq (j + 8)) = y
    lib_ring

end BoxOpen

#print axioms BoxOpen.shift_pt
#print axioms BoxOpen.shift
#print axioms BoxOpen.shift_le
#print axioms BoxOpen.box_open
#print axioms BoxOpen.close_open
