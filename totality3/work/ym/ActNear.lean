/-
  ym/ActNear — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14n): the action near the configuration 1 is at most a sum over the links.
    d_two    1 − re(ab) ≤ 2 (1 − re a) + 2 (1 − re b) for unit quaternions;  d_four  so for a plaquette ≤ 8 times the sum over its four links
    lsum     a sum over the numbers of the links is a sum over the sites and the directions
    act_k    the action plus K is its largest value X, K the sum of β (1 − w_p)
    k_le     **0 ≤ K ≤ 48 β Σ (1 − re u)**, the sum over all links of the box, for every box and with no volume factor
  Every link lies in six plaquettes; the shifts of the box do not change the sum over the sites (ym/PlaqMean.ss_sh).
  BandPlaq.PlaqB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ExpBump
import ym.PlaqMean
import ym.SymBg
import ym.BmpMean
import ym.SiteNum

namespace ActNear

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
open GBox (stG)
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)

/-- the defect of a link -/
def D (q : H4 Q) : Q := ratR.add ratR.one (ratR.neg q.w)

theorem d_nn (q : H4 Q) (h : qn ratR q = ratR.one) : ratO.le ratR.zero (D q) := to_sub ratR ratO _ _ (BmpMean.re_1 q h)

theorem d_qc (q : H4 Q) : D (qc ratR q) = D q := by
  cases q
  rfl

/-- **two factors** -/
theorem d_two (a b : H4 Q) (ha : qn ratR a = ratR.one) (hb : qn ratR b = ratR.one) : ratO.le (D (qm ratR a b)) (ratR.add (ratR.add (D a) (D a)) (ratR.add (D b) (D b))) := by
  cases a with | mk a0 av =>
  cases av with | mk a1 a2 a3 =>
  cases b with | mk b0 bv =>
  cases bv with | mk b1 b2 b3 =>
  have s0 := SphPos.sq0 (ratR.add (ratR.add a0 b0) (ratR.neg (ratR.add ratR.one ratR.one)))
  have s1 := SphPos.sq0 (ratR.add a1 (ratR.neg b1))
  have s2 := SphPos.sq0 (ratR.add a2 (ratR.neg b2))
  have s3 := SphPos.sq0 (ratR.add a3 (ratR.neg b3))
  have s := ratO.mul_nonneg _ _ BmpMean.hf0 (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s0 s1) (nn_add ratR ratO _ _ s2 s3))
  refine of_cert ratR ratO _ _ _ s (Eq.symm ?_)
  have e2 : ratR.add WedgeLoss.hf WedgeLoss.hf = ratR.one := LinkMass.hh1
  generalize WedgeLoss.hf = h at e2 ⊢
  refine Eq.trans (b := ratR.mul h (ratR.add (ratR.add (qn ratR ⟨a0, ⟨a1, a2, a3⟩⟩) (qn ratR ⟨b0, ⟨b1, b2, b3⟩⟩))
      (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (qm ratR ⟨a0, ⟨a1, a2, a3⟩⟩ ⟨b0, ⟨b1, b2, b3⟩⟩).w (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add a0 b0)))))))) ?_ ?_
  · dsimp only [qn, qm, TwistGap.nr, TwistGap.dot, TwistGap.cr, TwistGap.sc, TwistGap.ad]
    lib_ring
  · rw [ha, hb]
    unfold D
    generalize (qm ratR ⟨a0, ⟨a1, a2, a3⟩⟩ ⟨b0, ⟨b1, b2, b3⟩⟩).w = w
    dsimp only
    refine Eq.trans (b := ratR.mul (ratR.add h h) (ratR.add (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (ratR.add w (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add a0 b0)))))) (by lib_ring) ?_
    rw [e2]
    lib_ring

/-- a plaquette is at most 1 -/
theorem re4_nn (p q r s : H4 Q) (hp : qn ratR p = ratR.one) (hq : qn ratR q = ratR.one) (hr : qn ratR r = ratR.one) (hs : qn ratR s = ratR.one) : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (re4 p q r s))) :=
  d_nn (qm ratR (qm ratR (qm ratR p q) (qc ratR r)) (qc ratR s)) (RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR p q hp hq) ((RectStokes.qn_qc ratR r).trans hr)) ((RectStokes.qn_qc ratR s).trans hs))

theorem c8 : cN ratR 8 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) := by decide

/-- **one plaquette** -/
theorem d_four (p q r s : H4 Q) (hp : qn ratR p = ratR.one) (hq : qn ratR q = ratR.one) (hr : qn ratR r = ratR.one) (hs : qn ratR s = ratR.one) :
    ratO.le (ratR.add ratR.one (ratR.neg (re4 p q r s))) (ratR.mul (cN ratR 8) (ratR.add (ratR.add (D p) (D q)) (ratR.add (D r) (D s)))) := by
  have hr' := (RectStokes.qn_qc ratR r).trans hr
  have hs' := (RectStokes.qn_qc ratR s).trans hs
  have u1 := RectStokes.un_mul ratR p q hp hq
  have u2 := RectStokes.un_mul ratR _ _ u1 hr'
  have a1 := to_sub ratR ratO _ _ (d_two p q hp hq)
  have a2 := to_sub ratR ratO _ _ (d_two _ _ u1 hr')
  have a3 := to_sub ratR ratO _ _ (d_two _ _ u2 hs')
  rw [d_qc] at a2 a3
  have r0 := d_nn r hr
  have s0 := d_nn s hs
  have r2 := nn_add ratR ratO _ _ r0 r0
  have s2 := nn_add ratR ratO _ _ s0 s0
  have b1 := nn_add ratR ratO _ _ a1 a1
  have b2 := nn_add ratR ratO _ _ b1 b1
  rw [c8]
  show ratO.le (D (qm ratR (qm ratR (qm ratR p q) (qc ratR r)) (qc ratR s))) _
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a3 (nn_add ratR ratO _ _ a2 a2)) (nn_add ratR ratO _ _ b2 (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ r2 r2) (nn_add ratR ratO _ _ s2 (nn_add ratR ratO _ _ s2 s2))))) (Eq.symm ?_)
  generalize D (qm ratR (qm ratR (qm ratR p q) (qc ratR r)) (qc ratR s)) = x1
  generalize D (qm ratR (qm ratR p q) (qc ratR r)) = x2
  generalize D (qm ratR p q) = x3
  generalize D p = y1
  generalize D q = y2
  generalize D r = y3
  generalize D s = y4
  lib_ring

/-! ## the numbers of the links -/

theorem rg_mul (f : Nat → Q) (b : Nat) : ∀ a, ss f (rg (a * b)) = ss (fun x => ss (fun y => f (x * b + y)) (rg b)) (rg a)
  | 0 => by
    rw [show 0 * b = 0 by lib_nat]
    rfl
  | a + 1 => by
    rw [show (a + 1) * b = a * b + b by lib_nat, SiteNum.ss_rg, rg_mul f b a]
    exact ratR.add_comm _ _

/-- **the sum over the links** -/
theorem lsum (f : Nat → Q) (s : St) : ss f (rg (nG s)) = ss (fun z => ss (fun μ => f (ix s z μ)) (rg 4)) (stG s) := by
  unfold nG
  rw [rg_mul, rg_mul, rg_mul, rg_mul, GBox.ss_st]
  rfl

/-! ## the action -/

section
variable (s : St) (β : Q) (u : St → Nat → H4 Q)

/-- all signs 1 -/
def s1 : St → Nat × Nat → Q := fun _ _ => ratR.one

/-- the largest value of the action -/
def X : Q := ss (fun _ => ss (fun _ => ratR.mul (ratR.mul β ratR.one) ratR.one) pls) (stG s)
/-- the distance from it -/
def K : Q := ss (fun z => ss (fun p => ratR.mul β (ratR.add ratR.one (ratR.neg (GBox.pl s u z p.1 p.2)))) pls) (stG s)

theorem act_k : ratR.add (Act s s1 β u) (K s β u) = X s β := by
  unfold Act K X
  rw [← GBox.ss_add]
  refine LatKer.ss_ext _ _ _ (fun z _ => ?_)
  rw [← GBox.ss_add]
  refine LatKer.ss_ext _ _ _ (fun p _ => ?_)
  show ratR.add (ratR.mul (ratR.mul β ratR.one) (GBox.pl s u z p.1 p.2)) _ = _
  generalize GBox.pl s u z p.1 p.2 = w
  lib_ring

/-- the sum of the defects of the links -/
def S : Q := ss (fun z => ss (fun μ => D (u z μ)) (rg 4)) (stG s)
/-- of one direction -/
def Sm (μ : Nat) : Q := ss (fun z => D (u z μ)) (stG s)

theorem s_sm : S s u = ratR.add (Sm s u 3) (ratR.add (Sm s u 2) (ratR.add (Sm s u 1) (ratR.add (Sm s u 0) ratR.zero))) := by
  unfold S
  rw [GBox.ss_comm]
  rfl

variable (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) (hβ : ratO.le ratR.zero β)

include hu hβ in
/-- **one plane** -/
theorem plane (p : Nat × Nat) : ratO.le (ss (fun z => ratR.mul β (ratR.add ratR.one (ratR.neg (GBox.pl s u z p.1 p.2)))) (stG s))
    (ratR.mul (ratR.mul β (cN ratR 8)) (ratR.add (ratR.add (Sm s u p.1) (Sm s u p.2)) (ratR.add (Sm s u p.1) (Sm s u p.2)))) := by
  have h := SymBg.ss_le (fun z => ratR.mul β (ratR.add ratR.one (ratR.neg (GBox.pl s u z p.1 p.2))))
    (fun z => ratR.mul (ratR.mul β (cN ratR 8)) (ratR.add (ratR.add (D (u z p.1)) (D (u (nx s z p.1) p.2))) (ratR.add (D (u (nx s z p.2) p.1)) (D (u z p.2))))) (stG s) (fun z _ => by
      have a := ratO.mul_nonneg _ _ hβ (to_sub ratR ratO _ _ (d_four _ _ _ _ (hu z p.1) (hu (nx s z p.1) p.2) (hu (nx s z p.2) p.1) (hu z p.2)))
      refine of_cert ratR ratO _ _ _ a (Eq.symm ?_)
      show ratR.mul β (ratR.add _ (ratR.neg (ratR.add ratR.one (ratR.neg (GBox.pl s u z p.1 p.2))))) = _
      generalize GBox.pl s u z p.1 p.2 = w
      generalize cN ratR 8 = c
      lib_ring)
  refine ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ ?_)
  rw [PlaqMean.ss_mul, GBox.ss_add, GBox.ss_add, GBox.ss_add, PlaqMean.ss_sh s (fun z => D (u z p.2)) p.1, PlaqMean.ss_sh s (fun z => D (u z p.1)) p.2]
  refine congrArg (ratR.mul _) ?_
  show ratR.add (ratR.add (Sm s u p.1) (Sm s u p.2)) (ratR.add (Sm s u p.1) (Sm s u p.2)) = _
  rfl

include hu hβ in
theorem k_nn : ratO.le ratR.zero (K s β u) := StartSmall.ss_nn _ (fun _ => StartSmall.ss_nn _ (fun _ => ratO.mul_nonneg _ _ hβ (re4_nn _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))) _) _

theorem c48 : cN ratR 48 = ratR.mul (cN ratR 8) (ratR.add (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (ratR.add ratR.one (ratR.add ratR.one ratR.one))) := by
  rw [show 48 = 8 * 6 from rfl, SU2CharExp.cN_mul]
  exact congrArg (ratR.mul (cN ratR 8)) (by decide)

include hu hβ in
/-- **the action near its largest value** -/
theorem k_le : ratO.le (K s β u) (ratR.mul (ratR.mul β (cN ratR 48)) (S s u)) := by
  unfold K
  rw [GBox.ss_comm]
  refine ratO.le_trans _ _ _ (SymBg.ss_le _ (fun p : Nat × Nat => ratR.mul (ratR.mul β (cN ratR 8)) (ratR.add (ratR.add (Sm s u p.1) (Sm s u p.2)) (ratR.add (Sm s u p.1) (Sm s u p.2)))) pls (fun p _ => plane s β u hu hβ p)) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [PlaqMean.ss_mul, s_sm, c48]
  generalize cN ratR 8 = c
  show ratR.mul (ratR.mul β c) (ratR.add (ratR.add (ratR.add (Sm s u 0) (Sm s u 1)) (ratR.add (Sm s u 0) (Sm s u 1))) (ratR.add (ratR.add (ratR.add (Sm s u 0) (Sm s u 2)) (ratR.add (Sm s u 0) (Sm s u 2)))
    (ratR.add (ratR.add (ratR.add (Sm s u 0) (Sm s u 3)) (ratR.add (Sm s u 0) (Sm s u 3))) (ratR.add (ratR.add (ratR.add (Sm s u 1) (Sm s u 2)) (ratR.add (Sm s u 1) (Sm s u 2)))
      (ratR.add (ratR.add (ratR.add (Sm s u 1) (Sm s u 3)) (ratR.add (Sm s u 1) (Sm s u 3))) (ratR.add (ratR.add (ratR.add (Sm s u 2) (Sm s u 3)) (ratR.add (Sm s u 2) (Sm s u 3))) ratR.zero)))))) = _
  generalize Sm s u 0 = a
  generalize Sm s u 1 = b
  generalize Sm s u 2 = d
  generalize Sm s u 3 = e
  lib_ring
end

end ActNear
#print axioms ActNear.d_nn
#print axioms ActNear.d_qc
#print axioms ActNear.d_two
#print axioms ActNear.c8
#print axioms ActNear.d_four
#print axioms ActNear.rg_mul
#print axioms ActNear.lsum
#print axioms ActNear.act_k
#print axioms ActNear.s_sm
#print axioms ActNear.plane
#print axioms ActNear.k_nn
#print axioms ActNear.c48
#print axioms ActNear.k_le
#print axioms ActNear.re4_nn
