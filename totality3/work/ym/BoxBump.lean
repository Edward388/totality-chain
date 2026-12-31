/-
  ym/BoxBump — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14n): **the partition function from below, with a constant to the power of the number of links**.
    vals     the partition function of any box of ym/GBox is a finite mean over the configurations of its links
    pnt      at every configuration g ex(X) ≤ ex(Act) + g ε, g the product over the links of ((1 + re u)/2)^κ, κ ≥ 96 β, X the largest value of the action
    zlow     **ex(X) ≤ ((κ + 1)²)^(number of links) Z + ε at all large orders, for every box and every κ ≥ 96 β**
  So per link the partition function loses at most a fixed power of β against the value at the configuration 1; no logarithm of the volume appears.
  This is the denominator for the filled mean of ym/ChessFour.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ActNear
import ym.KerSum

namespace BoxBump

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer SliceTwist LatKer Recode BoxKer StepAct Unroll TimeLay TrunProd TrBox TrFlux LimLe GSeq BoxIter
open TwistGap UnitAct IntStar
open TwistBox (St inc inc_lt rg rg_lt pls YL)
open RadMom (ab ab_add)
open ExpProdE (prodR sumR expR)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open SU2Char (cN)
open GBox (nx InS nG ix C4 ccast Act pl pt act_ext lq_eq zg_val Lg)
open PlaqMean (lk re4_cg em ec)
open YMChain (Pos)
open BoxDbl (b2 Vm)
open StepIns (tw tw_val)
open TrIns (int_w cf_st pw_ab sum_ab p3 p6)
open TimeIns (tz tz_lt step_box p_mem pr_xt cat3 fe_no tr_rt)
open MultiIns (kg kg_dom Pc kq_ins)
open OpPow (Dom)
open UVRec (to_sub of_cert nn_add)
open ExpGain (ex ex_nn)
open ActNear (d_nn S X K s1 act_k k_nn k_le lsum)
open ExpBump (o1 join bump pw0)
open BmpMean (zf zf_0 zf_1 re_1 re_m gf g1 gf_nn)
open LinkMass (ck)
open CubeMono (I I_cg I_c)
open SliceGp (Un unG vl vl_un)
open LinkInv (Pd wn ln wn_nn)
open PolyInv (Ri Li)
open ChiExp (Exa)
open HaarSum (enc enc_len enc_uc lq_enc int_sum)
open KerSum (dg_ex)
open PolyMap (dg_le)
open GaussSum (sm)
open SheetSum (qo)

/-! ## the finite mean -/

theorem vals (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) : ∃ D0, ∀ (D : Nat) (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D →
    zn s σ β m = I ratR (wn w (nG s)) (ln l (nG s)) (fun x => ex (od m) (Act s σ β (fun z μ => vl ratR (nG s) x (ix s z μ)))) := by
  obtain ⟨D0, h3⟩ := dg_ex (LatKer.Eh (TwistBox.YL 2 β (Lg s σ)) (od m))
  refine ⟨D0, fun D w l hD hx => ?_⟩
  show ratR.mul (cfQ (od m)) (integN SU2 haarSU2 (nG s) (LatKer.Eh (TwistBox.YL 2 β (Lg s σ)) (od m))) = _
  rw [int_sum w l D hx _ _ (dg_le D0 D hD _ h3), ← I_c]
  refine I_cg ratR _ _ _ _ (fun x => ?_)
  rw [zg_val s σ β (od m) _ (enc_len _ x) (enc_uc _ x), TrBox.e_norm]
  exact congrArg (ExpProdE.expR ratR cfQ (od m)) (act_ext _ _ _ _ _ (fun z μ _ _ => lq_enc _ x _))

/-! ## the function of the links -/

/-- the configuration 1 -/
def eb : (n : Nat) → SliceGp.Cf ratR n
  | 0 => ()
  | n + 1 => (⟨qo ratR, RectStokes.qo_un ratR⟩, eb n)

/-- Σ (1 − re u)/2 -/
def tl : (n : Nat) → SliceGp.Cf ratR n → Q
  | 0, _ => ratR.zero
  | n + 1, x => ratR.add (ratR.add ratR.one (ratR.neg (zf x.1.1.w))) (tl n x.2)

theorem uq (q : H4 Q) : (qm ratR (qc ratR (qo ratR)) q).w = q.w := by
  cases q with | mk q0 qv =>
  cases qv
  dsimp only [qm, qc, qo, TwistGap.dot, TwistGap.ng]
  lib_ring

theorem zf_nn (x : Un ratR) : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (zf x.1.w))) := to_sub ratR ratO _ _ (zf_1 _ (re_1 x.1 x.2))

theorem tl_nn : ∀ (n : Nat) (x : SliceGp.Cf ratR n), ratO.le ratR.zero (tl n x)
  | 0, _ => ratO.le_refl _
  | n + 1, x => nn_add ratR ratO _ _ (zf_nn x.1) (tl_nn n x.2)

/-- **the product over the links** -/
theorem gfb (N κ : Nat) : ∀ (n : Nat) (x : SliceGp.Cf ratR n), ratO.le (ratR.mul (gf κ n (eb n) x) (ex N (ratR.mul (cN ratR κ) (tl n x)))) ratR.one
  | 0, _ => by
    show ratO.le (ratR.mul ratR.one (ex N (ratR.mul (cN ratR κ) ratR.zero))) ratR.one
    rw [show ratR.mul (cN ratR κ) ratR.zero = ratR.zero by
      generalize cN ratR κ = c
      lib_ring, ExpBump.ex0]
    exact R2aAbs.leq ratR ratO _ _ (ratR.one_mul _)
  | n + 1, x => by
    have c0 := SU2CharExp.cN_nn ratR ratO o1 κ
    have z0 := zf_0 _ (re_m x.1.1 x.1.2)
    have z1 := zf_1 _ (re_1 x.1.1 x.1.2)
    have j := join N _ _ _ _ (pw0 _ z0 κ) (gf_nn κ n (eb n) x.2) (ratO.mul_nonneg _ _ c0 (zf_nn x.1)) (ratO.mul_nonneg _ _ c0 (tl_nn n x.2)) (bump N _ z0 z1 κ) (gfb N κ n x.2)
    show ratO.le (ratR.mul (ratR.mul (pwR ratR (zf (qm ratR (qc ratR (qo ratR)) x.1.1).w) κ) (gf κ n (eb n) x.2)) (ex N (ratR.mul (cN ratR κ) (ratR.add (ratR.add ratR.one (ratR.neg (zf x.1.1.w))) (tl n x.2))))) ratR.one
    rw [uq, show ratR.mul (cN ratR κ) (ratR.add (ratR.add ratR.one (ratR.neg (zf x.1.1.w))) (tl n x.2)) = ratR.add (ratR.mul (cN ratR κ) (ratR.add ratR.one (ratR.neg (zf x.1.1.w)))) (ratR.mul (cN ratR κ) (tl n x.2)) by
      generalize cN ratR κ = c
      generalize zf x.1.1.w = a
      generalize tl n x.2 = b
      lib_ring]
    exact j

theorem d_zf (q : H4 Q) : ActNear.D q = ratR.add (ratR.add ratR.one (ratR.neg (zf q.w))) (ratR.add ratR.one (ratR.neg (zf q.w))) := by
  unfold ActNear.D zf
  generalize q.w = a
  have e2 : ratR.add WedgeLoss.hf WedgeLoss.hf = ratR.one := LinkMass.hh1
  generalize WedgeLoss.hf = h at e2 ⊢
  refine Eq.trans (b := ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul (ratR.add h h) (ratR.add ratR.one a)))) ?_ (by lib_ring)
  rw [e2]
  lib_ring

/-- the sum of the defects of the links -/
theorem tl_ss : ∀ (n : Nat) (x : SliceGp.Cf ratR n), ss (fun i => ActNear.D (vl ratR n x i)) (rg n) = ratR.add (tl n x) (tl n x)
  | 0, _ => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | n + 1, x => by
    rw [PlaqMean.ss_low]
    show ratR.add (ss (fun i => ActNear.D (vl ratR n x.2 i)) (rg n)) (ActNear.D x.1.1) = ratR.add (ratR.add (ratR.add ratR.one (ratR.neg (zf x.1.1.w))) (tl n x.2)) (ratR.add (ratR.add ratR.one (ratR.neg (zf x.1.1.w))) (tl n x.2))
    rw [tl_ss n x.2, d_zf]
    generalize ratR.add ratR.one (ratR.neg (zf x.1.1.w)) = a
    generalize tl n x.2 = b
    lib_ring

/-! ## at a configuration -/

section
variable (s : St) (β : Q) (hβ : ratO.le ratR.zero β)

/-- the links of the box -/
def lk' (x : SliceGp.Cf ratR (nG s)) : St → Nat → H4 Q := fun z μ => vl ratR (nG s) x (ix s z μ)

theorem s_tl (x : SliceGp.Cf ratR (nG s)) : S s (lk' s x) = ratR.add (tl (nG s) x) (tl (nG s) x) :=
  (lsum (fun i => ActNear.D (vl ratR (nG s) x i)) s).symm.trans (tl_ss (nG s) x)

include hβ in
theorem act_ab (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) : ab ratR ratO (Act s s1 β u) (X s β) :=
  ab_ss _ _ _ (fun z _ => ab_ss _ _ _ (fun p _ => ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ hβ) (ab_self _ one_nn)) (re4_ab _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))))

include hβ in
theorem x_nn : ratO.le ratR.zero (X s β) := StartSmall.ss_nn _ (fun _ => StartSmall.ss_nn _ (fun _ => ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hβ one_nn) one_nn) _) _

/-- at an even order the exponential is not negative -/
theorem ex_ev (m : Nat) (y : Q) : ratO.le ratR.zero (ex (od m) y) := by
  show ratO.le ratR.zero (ExpProdE.expR ratR cfQ (od m) y)
  rw [← TrBox.e_norm]
  exact ratO.mul_nonneg _ _ (ExpRat.cfQ_nn _) (ratO.le_trans _ _ _ one_nn (BoxIter.e_low y m))

theorem c96 : ratR.mul (cN ratR 48) (ratR.add ratR.one ratR.one) = cN ratR 96 := by
  rw [show 96 = 48 * 2 from rfl, SU2CharExp.cN_mul]
  exact congrArg (ratR.mul (cN ratR 48)) (by decide)

include hβ in
/-- **the weight against the product over the links** -/
theorem pnt (κ : Nat) (hκ : ratO.le (ratR.mul β (cN ratR 96)) (cN ratR κ)) (ε : Q) (hε : Pos ratR ratO ε) : ∃ N0, ∀ j (x : SliceGp.Cf ratR (nG s)),
    ratO.le (ratR.mul (gf κ (nG s) (eb _) x) (ex (od (N0 + j)) (X s β))) (ratR.add (ex (od (N0 + j)) (Act s s1 β (lk' s x))) (ratR.mul (gf κ (nG s) (eb _) x) ε)) := by
  have X0 := x_nn s β hβ
  obtain ⟨N0, h⟩ := ExpShift.pair (ratR.add (X s β) (X s β)) ε (nn_add ratR ratO _ _ X0 X0) hε.1 hε.2
  refine ⟨N0, fun j x => ?_⟩
  have hu : ∀ z μ, qn ratR (lk' s x z μ) = ratR.one := fun z μ => vl_un ratR (nG s) x _
  have a := act_ab s β hβ _ hu
  have e := act_k s β (lk' s x)
  have k0 := k_nn s β _ hu hβ
  have k1 := k_le s β _ hu hβ
  rw [s_tl] at k1
  have aK : ab ratR ratO (Act s s1 β (lk' s x)) (ratR.add (X s β) (X s β)) := RadMom.ab_le ratR ratO _ _ _ a (of_cert ratR ratO _ _ _ X0 (by
    generalize X s β = y
    lib_ring))
  have kK : ab ratR ratO (K s β (lk' s x)) (ratR.add (X s β) (X s β)) := RadMom.ab_le ratR ratO _ _ _ (ab_self _ k0) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a.2) (by
    rw [← e]
    generalize Act s s1 β (lk' s x) = y
    generalize K s β (lk' s x) = z
    lib_ring))
  have t0 := tl_nn (nG s) x
  have k2 : ratO.le (K s β (lk' s x)) (ratR.mul (cN ratR κ) (tl (nG s) x)) := by
    refine ratO.le_trans _ _ _ k1 (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ t0 (to_sub ratR ratO _ _ hκ)) ?_)
    rw [← c96]
    generalize cN ratR κ = c
    generalize cN ratR 48 = d
    generalize tl (nG s) x = t
    lib_ring
  have p := h (N0 + j + j + 2) _ _ aK kK
  rw [show N0 + (N0 + j + j + 2) = od (N0 + j) by
    show _ = 2 * (N0 + j) + 2
    lib_nat, e] at p
  have g0 := gf_nn κ (nG s) (eb _) x
  have m := ExpProdTail.mul_le_l ratR ratO _ g0 (TrunStep.ex_mo (od (N0 + j)) _ _ k0 k2)
  have m1 := ratO.le_trans _ _ _ m (gfb (od (N0 + j)) κ (nG s) x)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ g0 (to_sub ratR ratO _ _ p.2)) (ratO.mul_nonneg _ _ (ex_ev (N0 + j) (Act s s1 β (lk' s x))) (to_sub ratR ratO _ _ m1))) (Eq.symm ?_)
  generalize ex (od (N0 + j)) (Act s s1 β (lk' s x)) = y1
  generalize ex (od (N0 + j)) (X s β) = y2
  generalize ex (od (N0 + j)) (K s β (lk' s x)) = y3
  generalize gf κ (nG s) (eb _) x = y4
  lib_ring

include hβ in
/-- **the partition function from below** -/
theorem zlow (κ : Nat) (hκ : ratO.le (ratR.mul β (cN ratR 96)) (cN ratR κ)) (ε : Q) (hε : Pos ratR ratO ε) (hε1 : ratO.le ε ratR.one) : ∃ N0, ∀ j,
    ratO.le (ex (od (N0 + j)) (X s β)) (ratR.add (ratR.mul (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) (nG s)) (zn s s1 β (N0 + j))) ε) := by
  obtain ⟨N0, h⟩ := pnt s β hβ κ hκ ε hε
  refine ⟨N0, fun j => ?_⟩
  obtain ⟨D0, hv⟩ := vals s s1 β (N0 + j)
  obtain ⟨w, l, w0, w1, hq, hx⟩ := ChiExp.oneX (D0 + κ)
  have hk : κ ≤ D0 + κ := Nat.le_add_left κ D0
  have W := wn_nn w w0 (nG s)
  have i := GridAve.I_mo (wn w (nG s)) (ln l (nG s)) W _ _ (fun x _ => h j x)
  have e1 : I ratR (wn w (nG s)) (ln l (nG s)) (fun x => ratR.mul (gf κ (nG s) (eb _) x) (ex (od (N0 + j)) (X s β))) = ratR.mul (ex (od (N0 + j)) (X s β)) (pwR ratR (ck w l κ) (nG s)) := by
    rw [← BmpMean.mean (w := w) (l := l) (D := D0 + κ) hq κ hk (nG s) (eb _), ← GridAve.I_ml]
    exact I_cg ratR _ _ _ _ (fun x => ratR.mul_comm _ _)
  have e2 : I ratR (wn w (nG s)) (ln l (nG s)) (fun x => ratR.mul (gf κ (nG s) (eb _) x) ε) = ratR.mul ε (pwR ratR (ck w l κ) (nG s)) := by
    rw [← BmpMean.mean (w := w) (l := l) (D := D0 + κ) hq κ hk (nG s) (eb _), ← GridAve.I_ml]
    exact I_cg ratR _ _ _ _ (fun x => ratR.mul_comm _ _)
  rw [GridAve.I_ad, e1, e2] at i
  rw [hv (D0 + κ) w l (Nat.le_add_right D0 κ) hx]
  have c0 := pw0 _ (SU2CharExp.cN_nn ratR ratO o1 ((κ + 1) * (κ + 1))) (nG s)
  have cv : ratO.le ratR.one (ratR.mul (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) (nG s)) (pwR ratR (ck w l κ) (nG s))) := by
    have a : ratO.le ratR.one (pwR ratR (ratR.mul (cN ratR ((κ + 1) * (κ + 1))) (ck w l κ)) (nG s)) := by
      have b := Count.pw_mono ratR ratO o1 _ (BmpMean.lo (w := w) (l := l) (D := D0 + κ) hx κ hk) 0 (nG s)
      rw [Nat.zero_add] at b
      exact b
    rw [FamLim.pw_mulR] at a
    exact a
  have x1 := ratO.le_trans _ _ _ hε1 (StepVal.ex_ge (od (N0 + j)) (X s β) (x_nn s β hβ))
  have a1 := ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ i)
  have a2 := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ cv) (to_sub ratR ratO _ _ x1)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a1 a2) (Eq.symm ?_)
  show ratR.add (ratR.mul _ (ratR.add (ratR.add (I ratR (wn w (nG s)) (ln l (nG s)) (fun x => ex (od (N0 + j)) (Act s s1 β (fun z μ => vl ratR (nG s) x (ix s z μ))))) _) _)) _ = _
  generalize I ratR (wn w (nG s)) (ln l (nG s)) (fun x => ex (od (N0 + j)) (Act s s1 β (fun z μ => vl ratR (nG s) x (ix s z μ)))) = z
  generalize ex (od (N0 + j)) (X s β) = y
  generalize pwR ratR (cN ratR ((κ + 1) * (κ + 1))) (nG s) = c
  generalize pwR ratR (ck w l κ) (nG s) = v
  lib_ring
end

end BoxBump
#print axioms BoxBump.vals
#print axioms BoxBump.uq
#print axioms BoxBump.zf_nn
#print axioms BoxBump.tl_nn
#print axioms BoxBump.gfb
#print axioms BoxBump.d_zf
#print axioms BoxBump.tl_ss
#print axioms BoxBump.s_tl
#print axioms BoxBump.act_ab
#print axioms BoxBump.x_nn
#print axioms BoxBump.ex_ev
#print axioms BoxBump.c96
#print axioms BoxBump.pnt
#print axioms BoxBump.zlow
