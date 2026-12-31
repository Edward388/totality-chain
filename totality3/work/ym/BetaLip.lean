/-
  ym/BetaLip — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14t1): continuity in β, uniformly in the order of truncation.
    ex_lip   |ex N x − ex N y| ≤ δ ex N (1 + M) for |x|, |y| ≤ M and |x − y| ≤ δ
    act_li   the action is linear in β
    lip      **for every box, every bound G of β and every ε > 0 there is a > 0 such that a change of β by at most a changes the partition function and the insertion of any plaquette by at
             most ε, at every order**, and both are at most a constant C which depends on the box and G only
  The number a depends on the box.  BandPlaq.PlaqB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PlaqAny

namespace BetaLip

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
open LinkIntegral (pwR)
open ExpGain (ex)
open PlaqMean (iP_val)
open ClosedStep (F0)
open BoxBump (act_ab x_nn)
open ActNear (X)
open RadMom (ab ab_add ab_le)
open GBox (stG)
open TwistBox (sg)
open FluxSwap (PF)

/-! ## the exponential -/

section
variable (x y M δ : Q) (M0 : ratO.le ratR.zero M) (δ0 : ratO.le ratR.zero δ) (hx : ab ratR ratO x M) (hy : ab ratR ratO y M) (hd : ab ratR ratO (ratR.add x (ratR.neg y)) δ)

include M0 hy in
theorem pw_b : ∀ n, ab ratR ratO (pwR ratR y n) (pwR ratR (ratR.add ratR.one M) n)
  | 0 => ab_self _ one_nn
  | n + 1 => ab_mul2 _ _ _ _ (pw_b n) (ab_le ratR ratO _ _ _ hy (of_cert ratR ratO _ _ _ one_nn (by lib_ring)))

include M0 δ0 hx hy hd in
theorem pw_l : ∀ n, ab ratR ratO (ratR.add (pwR ratR x n) (ratR.neg (pwR ratR y n))) (ratR.mul δ (pwR ratR (ratR.add ratR.one M) n))
  | 0 => by
    show ab ratR ratO (ratR.add ratR.one (ratR.neg ratR.one)) (ratR.mul δ ratR.one)
    rw [show ratR.add ratR.one (ratR.neg ratR.one) = ratR.mul ratR.zero ratR.one by lib_ring]
    exact ab_mul2 _ _ _ _ ⟨δ0, by
      rw [show ratR.neg ratR.zero = ratR.zero by lib_ring]
      exact δ0⟩ (ab_self _ one_nn)
  | n + 1 => by
    have a := ab_add ratR ratO _ _ _ _ (ab_mul2 _ _ _ _ (pw_l n) hx) (ab_mul2 _ _ _ _ (pw_b y M M0 hy n) hd)
    have e1 : ratR.add (ratR.mul (ratR.add (pwR ratR x n) (ratR.neg (pwR ratR y n))) x) (ratR.mul (pwR ratR y n) (ratR.add x (ratR.neg y))) = ratR.add (pwR ratR x (n + 1)) (ratR.neg (pwR ratR y (n + 1))) := by
      show _ = ratR.add (ratR.mul (pwR ratR x n) x) (ratR.neg (ratR.mul (pwR ratR y n) y))
      generalize pwR ratR x n = u
      generalize pwR ratR y n = v
      lib_ring
    have e2 : ratR.add (ratR.mul (ratR.mul δ (pwR ratR (ratR.add ratR.one M) n)) M) (ratR.mul (pwR ratR (ratR.add ratR.one M) n) δ) = ratR.mul δ (pwR ratR (ratR.add ratR.one M) (n + 1)) := by
      show _ = ratR.mul δ (ratR.mul (pwR ratR (ratR.add ratR.one M) n) (ratR.add ratR.one M))
      generalize pwR ratR (ratR.add ratR.one M) n = u
      lib_ring
    rw [e1, e2] at a
    exact a

theorem tk_l (n : Nat) (h : ab ratR ratO (ratR.add (pwR ratR x n) (ratR.neg (pwR ratR y n))) (ratR.mul δ (pwR ratR (ratR.add ratR.one M) n))) :
    ab ratR ratO (ratR.add (ratR.mul (cfQ n) (pwR ratR x n)) (ratR.neg (ratR.mul (cfQ n) (pwR ratR y n)))) (ratR.mul δ (ratR.mul (cfQ n) (pwR ratR (ratR.add ratR.one M) n))) := by
  have a := ab_mul2 _ _ _ _ (ab_self _ (ExpRat.cfQ_nn n)) h
  have e1 : ratR.mul (cfQ n) (ratR.add (pwR ratR x n) (ratR.neg (pwR ratR y n))) = ratR.add (ratR.mul (cfQ n) (pwR ratR x n)) (ratR.neg (ratR.mul (cfQ n) (pwR ratR y n))) := by
    generalize pwR ratR x n = u
    generalize pwR ratR y n = v
    lib_ring
  have e2 : ratR.mul (cfQ n) (ratR.mul δ (pwR ratR (ratR.add ratR.one M) n)) = ratR.mul δ (ratR.mul (cfQ n) (pwR ratR (ratR.add ratR.one M) n)) := by
    generalize pwR ratR (ratR.add ratR.one M) n = u
    lib_ring
  rw [e1, e2] at a
  exact a

include M0 δ0 hx hy hd in
/-- **the exponential** -/
theorem ex_lip : ∀ N, ab ratR ratO (ratR.add (ex N x) (ratR.neg (ex N y))) (ratR.mul δ (ex N (ratR.add ratR.one M)))
  | 0 => by
    have a := tk_l x y M δ 0 (pw_l x y M δ M0 δ0 hx hy hd 0)
    have e1 : ∀ t : Q, ex 0 t = ratR.mul (cfQ 0) (pwR ratR t 0) := fun t => ratR.zero_add _
    rw [e1, e1, e1]
    exact a
  | N + 1 => by
    have a := ab_add ratR ratO _ _ _ _ (ex_lip N) (tk_l x y M δ (N + 1) (pw_l x y M δ M0 δ0 hx hy hd (N + 1)))
    have e1 : ∀ t : Q, ex (N + 1) t = ratR.add (ex N t) (ratR.mul (cfQ (N + 1)) (pwR ratR t (N + 1))) := fun t => rfl
    rw [e1, e1, e1]
    generalize ratR.mul (cfQ (N + 1)) (pwR ratR x (N + 1)) = u1 at a ⊢
    generalize ratR.mul (cfQ (N + 1)) (pwR ratR y (N + 1)) = u2 at a ⊢
    generalize ratR.mul (cfQ (N + 1)) (pwR ratR (ratR.add ratR.one M) (N + 1)) = u3 at a ⊢
    generalize ex N x = v1 at a ⊢
    generalize ex N y = v2 at a ⊢
    generalize ex N (ratR.add ratR.one M) = v3 at a ⊢
    have e2 : ratR.add (ratR.add v1 (ratR.neg v2)) (ratR.add u1 (ratR.neg u2)) = ratR.add (ratR.add v1 u1) (ratR.neg (ratR.add v2 u2)) := by lib_ring
    have e3 : ratR.add (ratR.mul δ v3) (ratR.mul δ u3) = ratR.mul δ (ratR.add v3 u3) := by lib_ring
    rw [e2, e3] at a
    exact a
end

/-! ## the action -/

theorem act_li (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → H4 Q) : Act s σ β u = ratR.mul β (Act s σ ratR.one u) := by
  refine Eq.trans ?_ (PlaqAny.ss_mu β (fun z => ss (pt s σ ratR.one u z) pls) (stG s))
  refine LatKer.ss_ext _ _ _ (fun z _ => Eq.trans ?_ (PlaqAny.ss_mu β (pt s σ ratR.one u z) pls))
  refine LatKer.ss_ext _ _ _ (fun p _ => ?_)
  show ratR.mul (ratR.mul β (σ z p)) (GBox.pl s u z p.1 p.2) = ratR.mul β (ratR.mul (ratR.mul ratR.one (σ z p)) (GBox.pl s u z p.1 p.2))
  generalize GBox.pl s u z p.1 p.2 = w
  generalize σ z p = v
  lib_ring

/-- the partition function at a configuration -/
theorem z_ev (s : St) (β : Q) (m : Nat) (c : Cf) (hc : c.length = nG s) (uc : UC c) :
    evC SU2.N (mpMul (mpC (cfQ (od m))) (Eh (YL 2 β (Lg s (sg F0))) (od m))) c = ex (od m) (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) := by
  rw [em, ec, zg_val s (sg F0) β _ c hc uc]
  exact e_norm _ _

/-- the insertion at a configuration -/
theorem q_ev (s : St) (β : Q) (m : Nat) (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) (c : Cf) (hc : c.length = nG s) (uc : UC c) :
    evC SU2.N (PlaqMean.iP s (sg F0) β m [lk s (sg F0) z p]) c =
      ratR.mul (pt s (sg F0) ratR.one (fun z μ => lq c (ix s z μ)) z p) (ex (2 * m + 1) (Act s (sg F0) β (fun z μ => lq c (ix s z μ)))) := by
  rw [iP_val s (sg F0) β m z hz p hp c hc uc, show ratR.mul (cfQ (od m)) (cN ratR (od m)) = cfQ (2 * m + 1) from cf_st (2 * m + 1)]
  have e : ex (2 * m + 1) (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) = ratR.mul (cfQ (2 * m + 1)) (PolyJensen.E ratR (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) (2 * m + 1)) := (e_norm _ _).symm
  rw [e]
  generalize PolyJensen.E ratR (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) (2 * m + 1) = x1
  generalize pt s (sg F0) ratR.one (fun z μ => lq c (ix s z μ)) z p = x2
  lib_ring

/-! ## the integrals -/

theorem int_ab' (n : Nat) (F : MP) (T : Q) (h : ∀ c : Cf, c.length = n → UC c → ab ratR ratO (evC SU2.N F c) T) : ab ratR ratO (integN SU2 haarSU2 n F) T := by
  have k : integN SU2 haarSU2 n (mpC T) = T := HaarE.I_const ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok n) _
  have a := int_mono n F (mpC T) (fun c hc uc => by
    rw [ec]
    exact (h c hc uc).1)
  have b := int_mono n (mpMul (mpC (ratR.neg ratR.one)) F) (mpC T) (fun c hc uc => by
    rw [em, ec, ec, show ratR.mul (ratR.neg ratR.one) (evC SU2.N F c) = ratR.neg (evC SU2.N F c) by lib_ring]
    exact (h c hc uc).2)
  rw [k] at a
  rw [k, HaarGenE.integN_smul SU2 haarSU2] at b
  refine ⟨a, ?_⟩
  rw [show ratR.neg (integN SU2 haarSU2 n F) = ratR.mul (ratR.neg ratR.one) (integN SU2 haarSU2 n F) by lib_ring]
  exact b

theorem int_sub (n : Nat) (F H : MP) (T : Q) (h : ∀ c : Cf, c.length = n → UC c → ab ratR ratO (ratR.add (evC SU2.N F c) (ratR.neg (evC SU2.N H c))) T) :
    ab ratR ratO (ratR.add (integN SU2 haarSU2 n F) (ratR.neg (integN SU2 haarSU2 n H))) T := by
  have a := TrunProd.int_le_add n F H T (fun c hc uc => of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (h c hc uc).1) (by
    generalize evC SU2.N F c = x
    generalize evC SU2.N H c = y
    lib_ring))
  have b := TrunProd.int_le_add n H F T (fun c hc uc => of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (h c hc uc).2) (by
    generalize evC SU2.N F c = x
    generalize evC SU2.N H c = y
    lib_ring))
  constructor
  · refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) ?_
    generalize integN SU2 haarSU2 n F = x
    generalize integN SU2 haarSU2 n H = y
    lib_ring
  · refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b) ?_
    generalize integN SU2 haarSU2 n F = x
    generalize integN SU2 haarSU2 n H = y
    lib_ring

/-- **continuity in β** -/
theorem lip (s : St) (G : Q) (G0 : ratO.le ratR.zero G) : ∃ C, ratO.le ratR.zero C ∧
    (∀ β, ratO.le ratR.zero β → ratO.le β (ratR.add G ratR.one) → ∀ m, ab ratR ratO (PF s F0 β m) C ∧ ∀ z, InS s z → ∀ p, p ∈ pls → ab ratR ratO (PlaqMean.qp s (sg F0) β z p m) C) ∧
    ∀ ε, Pos ratR ratO ε → ∃ a, Pos ratR ratO a ∧ ratO.le a ratR.one ∧ ∀ β β', ratO.le ratR.zero β' → ratO.le β' G → ratO.le β' β → ratO.le β (ratR.add β' a) →
      ∀ m, ab ratR ratO (ratR.add (PF s F0 β m) (ratR.neg (PF s F0 β' m))) ε ∧
        ∀ z, InS s z → ∀ p, p ∈ pls → ab ratR ratO (ratR.add (PlaqMean.qp s (sg F0) β z p m) (ratR.neg (PlaqMean.qp s (sg F0) β' z p m))) ε := by
  have X0 := x_nn s ratR.one one_nn
  have G1 := nn_add ratR ratO _ _ G0 one_nn
  have M0 := ratO.mul_nonneg _ _ G1 X0
  have K0 := nn_add ratR ratO _ _ one_nn M0
  obtain ⟨N1, hN⟩ := ZNGBound.expR_unif (ratR.add ratR.one (ratR.mul (ratR.add G ratR.one) (X s ratR.one))) K0
  have C0 := nn_add ratR ratO _ _ (ExpGain.ex_nn N1 _ K0) (nn_add ratR ratO _ _ one_nn one_nn)
  have hN' : ∀ N, ratO.le (ex N (ratR.add ratR.one (ratR.mul (ratR.add G ratR.one) (X s ratR.one)))) (ratR.add (ex N1 (ratR.add ratR.one (ratR.mul (ratR.add G ratR.one) (X s ratR.one)))) (ratR.add ratR.one ratR.one)) := hN
  revert C0 hN'
  generalize ratR.add (ex N1 (ratR.add ratR.one (ratR.mul (ratR.add G ratR.one) (X s ratR.one)))) (ratR.add ratR.one ratR.one) = C
  intro C0 hN'
  have a1 : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ab ratR ratO (Act s (sg F0) ratR.one u) (X s ratR.one) := fun u hu => act_ab s ratR.one one_nn u hu
  have a2 : ∀ β, ratO.le ratR.zero β → ratO.le β (ratR.add G ratR.one) → ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ab ratR ratO (Act s (sg F0) β u) (ratR.mul (ratR.add G ratR.one) (X s ratR.one)) := fun β hβ hG u hu => by
    rw [act_li]
    exact ab_mul2 _ _ _ _ (ab_le ratR ratO _ _ _ (ab_self _ hβ) hG) (a1 u hu)
  have p1 : ∀ (u : St → Nat → H4 Q), (∀ z μ, qn ratR (u z μ) = ratR.one) → ∀ z p, ab ratR ratO (pt s (sg F0) ratR.one u z p) ratR.one := fun u hu z p => by
    have w := re4_ab _ _ _ _ (hu z p.1) (hu (nx s z p.1) p.2) (hu (nx s z p.2) p.1) (hu z p.2)
    have e : pt s (sg F0) ratR.one u z p = GBox.pl s u z p.1 p.2 := by
      show ratR.mul (ratR.mul ratR.one ratR.one) (GBox.pl s u z p.1 p.2) = _
      generalize GBox.pl s u z p.1 p.2 = v
      lib_ring
    rw [e]
    exact w
  have b1 : ∀ β, ratO.le ratR.zero β → ratO.le β (ratR.add G ratR.one) → ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ∀ N, ab ratR ratO (ex N (Act s (sg F0) β u)) C := fun β hβ hG u hu N =>
    ab_le ratR ratO _ _ _ (GSeq.ab_exp N _ _ (ab_le ratR ratO _ _ _ (a2 β hβ hG u hu) (of_cert ratR ratO _ _ _ one_nn (by
      generalize ratR.mul (ratR.add G ratR.one) (X s ratR.one) = t
      lib_ring)))) (hN' N)
  refine ⟨C, C0, fun β hβ hG m => ⟨?_, fun z hz p hp => ?_⟩, fun ε hε => ?_⟩
  · show ab ratR ratO (zn s (sg F0) β m) C
    rw [zn_int]
    refine int_ab' _ _ _ (fun c hc uc => ?_)
    rw [z_ev s β m c hc uc]
    exact b1 β hβ hG _ (fun _ _ => lq_un c _ uc) _
  · refine int_ab' _ _ _ (fun c hc uc => ?_)
    rw [q_ev s β m z hz p hp c hc uc]
    have h := ab_mul2 _ _ _ _ (p1 (fun z μ => lq c (ix s z μ)) (fun _ _ => lq_un c _ uc) z p) (b1 β hβ hG (fun z μ => lq c (ix s z μ)) (fun _ _ => lq_un c _ uc) (2 * m + 1))
    rw [ratR.one_mul] at h
    exact h
  · obtain ⟨η, hη, h1, h2⟩ := ChessTop.small ε hε
    have D0 := ratO.mul_nonneg _ _ X0 C0
    obtain ⟨a, ha, e⟩ := part (ratR.add ratR.one (ratR.mul (X s ratR.one) C)) η (pos_add _ _ LimLe.one_pos D0) hη
    have aη : ratO.le a η := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ D0 ha.1) (by
      rw [← e]
      generalize ratR.mul (X s ratR.one) C = t
      lib_ring)
    have ad : ratO.le (ratR.mul (ratR.mul a (X s ratR.one)) C) η := of_cert ratR ratO _ _ _ ha.1 (by
      rw [← e]
      generalize X s ratR.one = t
      lib_ring)
    have a11 := ratO.le_trans _ _ _ aη h1
    refine ⟨a, ha, a11, fun β β' hβ' hG hl hu' m => ?_⟩
    have hβ := ratO.le_trans _ _ _ hβ' hl
    have hG1 : ratO.le β (ratR.add G ratR.one) := ratO.le_trans _ _ _ hu' (ratO.add_le_add _ _ _ _ hG a11)
    have hG2 : ratO.le β' (ratR.add G ratR.one) := ratO.le_trans _ _ _ hl hG1
    have L : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ∀ N, ab ratR ratO (ratR.add (ex N (Act s (sg F0) β u)) (ratR.neg (ex N (Act s (sg F0) β' u)))) ε := fun u hu N => by
      have dd : ab ratR ratO (ratR.add β (ratR.neg β')) a := ⟨of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hu') (by lib_ring), of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ ha.1 (to_sub ratR ratO _ _ hl)) (by lib_ring)⟩
      have d1 : ab ratR ratO (ratR.add (Act s (sg F0) β u) (ratR.neg (Act s (sg F0) β' u))) (ratR.mul a (X s ratR.one)) := by
        have h := ab_mul2 _ _ _ _ dd (a1 u hu)
        rw [act_li s _ β, act_li s _ β']
        generalize Act s (sg F0) ratR.one u = t at h ⊢
        rw [show ratR.add (ratR.mul β t) (ratR.neg (ratR.mul β' t)) = ratR.mul (ratR.add β (ratR.neg β')) t by lib_ring]
        exact h
      have r := ex_lip _ _ _ _ M0 (ratO.mul_nonneg _ _ ha.1 X0) (a2 β hβ hG1 u hu) (a2 β' hβ' hG2 u hu) d1 N
      refine ab_le ratR ratO _ _ _ r (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (ratO.mul_nonneg _ _ ha.1 X0) (hN' N)) (ratO.le_trans _ _ _ ad h2))
    refine ⟨?_, fun z hz p hp => ?_⟩
    · show ab ratR ratO (ratR.add (zn s (sg F0) β m) (ratR.neg (zn s (sg F0) β' m))) ε
      rw [zn_int, zn_int]
      refine int_sub _ _ _ _ (fun c hc uc => ?_)
      rw [z_ev s β m c hc uc, z_ev s β' m c hc uc]
      exact L _ (fun _ _ => lq_un c _ uc) _
    · refine int_sub _ _ _ _ (fun c hc uc => ?_)
      rw [q_ev s β m z hz p hp c hc uc, q_ev s β' m z hz p hp c hc uc]
      have h := ab_mul2 _ _ _ _ (p1 (fun z μ => lq c (ix s z μ)) (fun _ _ => lq_un c _ uc) z p) (L (fun z μ => lq c (ix s z μ)) (fun _ _ => lq_un c _ uc) (2 * m + 1))
      rw [ratR.one_mul] at h
      generalize ex (2 * m + 1) (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) = x1 at h ⊢
      generalize ex (2 * m + 1) (Act s (sg F0) β' (fun z μ => lq c (ix s z μ))) = x2 at h ⊢
      generalize pt s (sg F0) ratR.one (fun z μ => lq c (ix s z μ)) z p = x3 at h ⊢
      rw [show ratR.add (ratR.mul x3 x1) (ratR.neg (ratR.mul x3 x2)) = ratR.mul x3 (ratR.add x1 (ratR.neg x2)) by lib_ring]
      exact h

end BetaLip
#print axioms BetaLip.pw_b
#print axioms BetaLip.pw_l
#print axioms BetaLip.tk_l
#print axioms BetaLip.ex_lip
#print axioms BetaLip.act_li
#print axioms BetaLip.z_ev
#print axioms BetaLip.q_ev
#print axioms BetaLip.int_ab'
#print axioms BetaLip.int_sub
#print axioms BetaLip.lip
