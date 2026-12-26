/-
  ym/ObsMean — T45, CL3, local observables, step 4: the mean of a product of plaquettes under the doubling of the time, in the box.
  l is a list of plaquettes of any planes at the times 0, ..., m, and oq its insertion (ym/ObsBox).  The numbers of time steps are
  T = 2^(j+2) blocks of m + 1 steps; with K + 1 the number of steps in T/2 blocks the boxes have K + 1, 2 (K + 1) and 4 (K + 1) steps.
    oq_bd     the insertions are bounded, with one bound for all orders of truncation
    kx_two    the numbers of steps of the blocks
    ob_tr     the inequality of ym/MultiIns for the normalised traces, at every order of truncation
    ob_eps    **if H² ≤ u A and A² ≤ (1 + ε) B, with H, A, B the partition functions of the three boxes, and a, c the insertions with
              2 (K + 1) and 4 (K + 1) steps, then (a A − c)^(T/2) ≤ u ε^(T/2 − 2) (A²)^(T/2)**
  So the mean of every product of plaquettes in a time interval changes by at most u^(2/T) ε^(1 − 4/T) when the time is doubled, at every
  coupling, with no constant depending on the space sides or on the number of plaquettes.  The bounds of the loss are hypotheses; they
  hold after a closed box.  Lean 4 core only, no axioms.
-/
import ym.ObsBox
import ym.InPlane

namespace ObsMean

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos SliceKer LatKer BoxKer StepAct TimeLay TrunProd TrBox TrFlux LimLe GSeq BoxIter UnitAct TwistGap
open TwistBox (St pls)
open RadMom (ab ab_add)
open ExpProdE (expR)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open SU2Char (cN)
open GBox (InS nG ix Act pt stG)
open PlaqMean (em ec)
open TrIns (cf_st)
open BoxDbl (b2 Vm An ta' ta_cl an_bd vsy pr_pos cf_pos eq_ref bd_const)
open ClosedStep (cm sq le_cg cm_le)
open TimeDecay (pw pw_nn)
open WedgeConv (Mj pw_R p_mul p_nn)
open PairBox (t1 t2)
open LocIns (kx)
open ObsBox (Ob Ok ot oq oI obs_cl Wo wo_dom op_val vo_ab)
open InPlane (Eb eb_cl eb_mul eb_nb le_two eb_pR le_pR pw_cl neg_cl bd_neg scale dT pr_two ta_nn dt_nn dt_cl)

/-! ## the numbers of steps -/

theorem kx_two (m b : Nat) : ∀ a, kx m (a + b + 1) = kx m a + kx m b + 1
  | 0 => by
    rw [Nat.zero_add]
    rfl
  | a + 1 => by
    rw [show a + 1 + b + 1 = (a + b + 1) + 1 by lib_nat]
    show m + kx m (a + b + 1) + 1 = m + kx m a + 1 + kx m b + 1
    rw [kx_two m b a]
    lib_nat

theorem kx_t1 (m b : Nat) : kx m (t1 b) = t1 (kx m b) := kx_two m b b

theorem ix_t (m a : Nat) : kx m (a + a) + 1 + m = t1 (kx m a) :=
  (show kx m (a + a) + 1 + m = m + kx m (a + a) + 1 by lib_nat).trans (kx_two m a a)

/-! ## the insertions are bounded -/

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

include hg hσ in
theorem oq_bd (n m : Nat) (hm : m ≤ n) (l : Ob) (hl : Ok L m l) : Bd (oq L g σ n l) := by
  have hs := BoxDbl.sg4_ab L σ hσ (fun _ => no)
  have hβ := BoxDbl.b2_nn g hg
  have pb : ∀ (u : St → Nat → H4 Q), (∀ z μ, qn ratR (u z μ) = ratR.one) → ∀ (z : St) (p : Nat × Nat), ab ratR ratO (pt (bx L n) (sg4 L σ (fun _ => no)) (b2 g) u z p) (ratR.mul (ratR.mul (b2 g) ratR.one) ratR.one) :=
    fun u hu z p => ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ hβ) (hs z p)) (re4_ab _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))
  let X : Q := ss (fun _ => ss (fun _ => ratR.mul (ratR.mul (b2 g) ratR.one) ratR.one) pls) (stG (bx L n))
  have xb : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ab ratR ratO (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) u) X := fun u hu =>
    ab_ss _ _ _ (fun z _ => ab_ss _ _ _ (fun p _ => pb u hu z p))
  have X0 : ratO.le ratR.zero X := RadMom.ab_nn ratR ratO _ _ (xb (fun _ _ => ⟨ratR.one, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩) (fun _ _ => RectStokes.qo_un ratR))
  obtain ⟨N1, h1⟩ := ZNGBound.expR_unif X X0
  have k : ∀ q, ab ratR ratO (oq L g σ n l q) (ratR.add (expR ratR cfQ N1 X) (ratR.add ratR.one ratR.one)) := fun q => by
    refine int_ab _ _ _ (fun c hc uc => ?_)
    unfold oI
    rw [em, em, ec, GBox.zg_val (bx L n) _ (b2 g) _ c hc uc, op_val L σ n m hm c hc uc l hl, show ratR.mul (cfQ (od q)) (cN ratR (od q)) = cfQ (2 * q + 1) from cf_st (2 * q + 1)]
    have a := ab_mul2 _ _ _ _ (vo_ab L n σ hσ (fun z μ => lq c (ix (bx L n) z μ)) (fun _ _ => lq_un c _ uc) l)
      (RadMom.ab_le ratR ratO _ _ _ (ab_exp (2 * q + 1) _ _ (xb (fun z μ => lq c (ix (bx L n) z μ)) (fun _ _ => lq_un c _ uc))) (h1 (2 * q + 1)))
    rw [← e_norm] at a
    generalize ratR.add (expR ratR cfQ N1 X) (ratR.add ratR.one ratR.one) = b at a ⊢
    generalize cfQ (2 * q + 1) = x1 at a ⊢
    generalize ObsBox.vO L n σ (fun z μ => lq c (ix (bx L n) z μ)) l = x2 at a ⊢
    generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (2 * q + 1) = x3 at a ⊢
    rw [show ratR.mul x1 (ratR.mul x2 x3) = ratR.mul x2 (ratR.mul x1 x3) by lib_ring, show b = ratR.mul ratR.one b from (ratR.one_mul b).symm]
    exact a
  exact ⟨_, RadMom.ab_nn ratR ratO _ _ (k 0), k⟩

/-! ## the traces -/

include hσ in
/-- **the normalised traces** -/
theorem ob_tr (m : Nat) (l : Ob) (hl : Ok L m l) (j b : Nat) (hb : b = t1 (Mj j)) (s : Nat) :
    ratO.le (pw (ratR.add (ratR.mul (ot L g σ (kx m (b + b)) m l s) (ta' L g σ (t1 (kx m b)) s)) (ratR.neg (ot L g σ (kx m (t1 b + t1 b)) m l s))) (j + 1))
      (ratR.mul (ratR.mul (ratR.mul (ta' L g σ (kx m b) s) (ta' L g σ (kx m b) s)) (ratR.mul (ta' L g σ (t1 (kx m b)) s) (ratR.mul (ta' L g σ (t1 (kx m b)) s) (ta' L g σ (t1 (kx m b)) s))))
        (ratR.mul (pwR ratR (dT L g σ (kx m b) s) (Mj j)) (pwR ratR (dT L g σ (kx m b) s) (Mj j)))) := by
  have q := MultiIns.multi_bd (Sl L) (Vm L g σ s) (vsy L g σ s) m (Wo L g σ s l) (fun i _ => wo_dom L g σ hσ s m l hl i) j b hb
  have z1 : LocIns.Zb (Sl L) (Vm L g σ s) m (b + b + 1) = tr (Sl L) (kp (Sl L) (Vm L g σ s) (t1 (kx m b))) :=
    congrArg (fun i => tr (Sl L) (kp (Sl L) (Vm L g σ s) i)) (kx_t1 m b)
  have z2 : LocIns.Zb (Sl L) (Vm L g σ s) m (b + b + 1 + (b + b + 1) + 1) = tr (Sl L) (kp (Sl L) (Vm L g σ s) (t2 (kx m b))) :=
    congrArg (fun i => tr (Sl L) (kp (Sl L) (Vm L g σ s) i)) ((kx_t1 m (t1 b)).trans (congrArg t1 (kx_t1 m b)))
  rw [z1, z2] at q
  have r := scale (pr (fun _ => cfQ (od s)) (kx m b + 1)) (pr (fun _ => cfQ (od s)) (t1 (kx m b) + 1)) _ _ _ _ _ (pr_two _ (kx m b)) j q
  unfold dT ot ta'
  rw [ix_t m b, ix_t m (t1 b), kx_t1 m b, pr_two _ (t1 (kx m b))]
  exact r

/-! ## the box -/

include hg hσ in
/-- **the mean of a product of plaquettes under the doubling of the time** -/
theorem ob_eps (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (m : Nat) (l : Ob) (hl : Ok L m l) (j b K : Nat) (hb : b = t1 (Mj j)) (hK : K = kx m b) (u ε : Q) (hε : ratO.le ratR.zero ε)
    (hH : Le (sq (An L g σ K)) (cm u (An L g σ (t1 K)))) (hA : Le (sq (An L g σ (t1 K))) (cm (ratR.add ratR.one ε) (An L g σ (t2 K)))) :
    Le (fun q => pw (ratR.add (ratR.mul (oq L g σ (t1 K) l q) (An L g σ (t1 K) q)) (ratR.neg (oq L g σ (t2 K) l q))) (j + 1))
      (cm (ratR.mul u (ratR.mul (pwR ratR ε (Mj j)) (pwR ratR ε (Mj j)))) (fun q => pw (ratR.mul (An L g σ (t1 K) q) (An L g σ (t1 K) q)) (j + 1))) := by
  have hK1 : K = t1 (kx m (Mj j)) := by rw [hK, hb]; exact kx_t1 m (Mj j)
  have mK : m ≤ K := by
    rw [hK, hb]
    show m ≤ m + kx m (Mj j + Mj j) + 1
    rw [Nat.add_assoc]
    exact Nat.le_add_right _ _
  have m1 : m ≤ t1 K := Nat.le_trans mK (Nat.le_trans (Nat.le_add_right K K) (Nat.le_succ _))
  have m2 : m ≤ t2 K := Nat.le_trans m1 (Nat.le_trans (Nat.le_add_right (t1 K) (t1 K)) (Nat.le_succ _))
  have tc := ta_cl L g σ hg hσ
  have bn := an_bd L g σ hg hσ
  have c1 : Eq2 (ot L g σ (kx m (b + b)) m l) (oq L g σ (t1 K) l) := by
    have a := obs_cl L g σ hg hσ (kx m (b + b)) m l hl
    rw [ix_t m b, ← hK] at a
    exact a
  have c2 : Eq2 (ot L g σ (kx m (t1 b + t1 b)) m l) (oq L g σ (t2 K) l) := by
    have a := obs_cl L g σ hg hσ (kx m (t1 b + t1 b)) m l hl
    rw [ix_t m (t1 b), kx_t1 m b, ← hK] at a
    exact a
  have bq1 := oq_bd L g σ hg hσ (t1 K) m m1 l hl
  have bq2 := oq_bd L g σ hg hσ (t2 K) m m2 l hl
  have cD := add_cl _ _ _ _ (mul_cl _ _ _ _ c1 (tc (t1 K)) bq1 (bn _)) (neg_cl _ _ c2)
  have bD := bd_add _ _ (bd_mul _ _ bq1 (bn (t1 K))) (bd_neg _ bq2)
  have l1 := eq_ge _ _ (pw_cl _ _ cD bD (j + 1))
  have tr0 : ∀ s, ratO.le (pw (ratR.add (ratR.mul (ot L g σ (kx m (b + b)) m l s) (ta' L g σ (t1 K) s)) (ratR.neg (ot L g σ (kx m (t1 b + t1 b)) m l s))) (j + 1))
      (ratR.mul (ratR.mul (ratR.mul (ta' L g σ K s) (ta' L g σ K s)) (ratR.mul (ta' L g σ (t1 K) s) (ratR.mul (ta' L g σ (t1 K) s) (ta' L g σ (t1 K) s))))
        (ratR.mul (pwR ratR (dT L g σ K s) (Mj j)) (pwR ratR (dT L g σ K s) (Mj j)))) := fun s => by
    rw [hK]
    exact ob_tr L g σ hσ m l hl j b hb s
  have l2 := le_of _ _ tr0
  refine le_tran _ _ _ l1 (le_tran _ _ _ l2 ?_)
  have an0 : ∀ n m, ratO.le ratR.zero (An L g σ (n + 1) m) := fun n m => ratO.le_trans _ _ _ one_nn (SideLim.an_ge L g σ hL n m)
  have eA : Eb (An L g σ (t1 K)) := eb_nb _ ⟨bn _, an0 (K + K)⟩
  have eT : Eb (ta' L g σ (t1 K)) := eb_cl _ _ (tc _) (bn _) (ta_nn L g σ K)
  have eY : Eb (ta' L g σ K) := eb_cl _ _ (tc _) (bn _) (by rw [hK1]; exact ta_nn L g σ (kx m (Mj j)))
  have dB : Bd (fun m => ratR.add (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m)) (ratR.neg (An L g σ (t2 K) m))) := bd_add _ _ (bd_mul _ _ (bn _) (bn _)) (bd_neg _ (bn _))
  have eD : Eb (dT L g σ K) := eb_cl _ _ (dt_cl L g σ hg hσ K) dB (dt_nn L g σ K)
  have eAA := eb_mul _ _ eA eA
  have eC : Eb (cm ε (fun m => ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m))) := eb_nb _ (ClosedStep.nb_cm ε hε _ ⟨bd_mul _ _ (bn _) (bn _), eAA.nn⟩)
  -- the loss
  have dl : Le (dT L g σ K) (cm ε (fun m => ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m))) := by
    refine le_tran _ _ _ (eq_le _ _ (dt_cl L g σ hg hσ K)) (le_tran _ (cm ε (An L g σ (t2 K))) _ ?_ (cm_le ε hε _ _ (BoxDbl.an_dbl L g σ hg hσ K)))
    refine le_cg _ _ _ _ (fun m => rfl) (fun m => ?_) (le_add _ _ _ _ hA (le_ref (fun m => ratR.neg (An L g σ (t2 K) m))))
    show ratR.add (ratR.mul (ratR.add ratR.one ε) (An L g σ (t2 K) m)) (ratR.neg (An L g σ (t2 K) m)) = ratR.mul ε (An L g σ (t2 K) m)
    generalize An L g σ (t2 K) m = x
    lib_ring
  have p1 : Le (fun m => ratR.mul (ta' L g σ K m) (ta' L g σ K m)) (cm u (An L g σ (t1 K))) := le_tran _ _ _ (eq_le _ _ (mul_cl _ _ _ _ (tc K) (tc K) (bn K) (bn K))) hH
  have p2 := eq_le _ _ (tc (t1 K))
  have p3 := le_two _ _ _ _ eT eAA p2 (le_two _ _ _ _ eT eA p2 p2)
  have pd := le_pR _ _ eD eC dl (Mj j)
  have eQ := eb_pR _ eD (Mj j)
  have eR := eb_pR _ eC (Mj j)
  have pf := le_two _ _ _ _ (eb_mul _ _ (eb_mul _ _ eY eY) (eb_mul _ _ eT (eb_mul _ _ eT eT))) (eb_mul _ _ eR eR)
    (le_two _ _ _ _ (eb_mul _ _ eY eY) (eb_mul _ _ eA eAA) p1 p3) (le_two _ _ _ _ eQ eR pd pd)
  refine le_cg _ _ _ _ (fun m => rfl) (fun m => ?_) pf
  show ratR.mul (ratR.mul (ratR.mul u (An L g σ (t1 K) m)) (ratR.mul (An L g σ (t1 K) m) (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m))))
      (ratR.mul (pwR ratR (ratR.mul ε (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m))) (Mj j)) (pwR ratR (ratR.mul ε (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m))) (Mj j))) =
    ratR.mul (ratR.mul u (ratR.mul (pwR ratR ε (Mj j)) (pwR ratR ε (Mj j)))) (ratR.mul (pw (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m)) j) (pw (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m)) j))
  rw [p_mul, pw_R]
  show _ = ratR.mul _ (ratR.mul (ratR.mul (pwR ratR (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m)) (Mj j)) (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m)))
    (ratR.mul (pwR ratR (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m)) (Mj j)) (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m))))
  generalize pwR ratR (ratR.mul (An L g σ (t1 K) m) (An L g σ (t1 K) m)) (Mj j) = a
  generalize pwR ratR ε (Mj j) = c
  generalize An L g σ (t1 K) m = x
  lib_ring

end

end ObsMean

#print axioms ObsMean.kx_two
#print axioms ObsMean.oq_bd
#print axioms ObsMean.ob_tr
#print axioms ObsMean.ob_eps
