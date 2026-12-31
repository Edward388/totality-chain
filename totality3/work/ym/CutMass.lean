/-
  ym/CutMass — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 7): the weight of the polynomial cut-off
  from below, with a power of its degree M.
    df_near    the defect of the plaquettes is at most 16 |P| θ² when every link is near 1 with the parameter θ
    gq_near    then g ≥ 1/2 when 16 M ≤ w², θ = 1/w, for every M' ≥ 1
    link       1 ≤ c μ₁ for the weight μ₁ of the links near 1, c = 4 y³, y = 513 (M + 1)², w = 4 (M + 1)
    cut_mass   **1 ≤ 2 (4 · 513³ (M + 1)⁶)^n ∫ g over n links**, for all exact sums of degree at least 512 (M + 1)², for every M' ≥ 1
  So the weight of the cut-off decreases like a power of 1/M only, and ym/PolyGeo makes the error M' (1 − ρ e₂)^M smaller than every power of it.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PolySg
import ym.BallNum
import ym.PolyGeo

namespace CutMass

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open TwistGap (H4 qm qc qn)
open GaussSum (sm)
open SliceGp (Un Cf vl vl_un)
open CubeMono (I I_c I_mo I_nn)
open LinkInv (wn ln wn_nn wn_one)
open SU2Char (cN)
open SlicePath (s1b smb)
open TrFloor (dfc un mun word4 sm_low smb_vl)
open PolySg (gq uq)
open BallMass (cn0 cn1 pw_nn)

section
variable (n : Nat) (P : List (Nat × Nat × Nat × Nat)) (θ : Q)

/-- the defect at links near 1 -/
theorem df_near (z : Cf ratR n) (hz : smb θ n z = true) : ratO.le (SliceCut.df n P z) (ratR.mul (cN ratR P.length) (dfc θ)) := by
  have ux := vl_un ratR n
  have uq' : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have a := sm_low (FlatStep.pl ratR (vl ratR n z)) (dfc θ) P (fun p _ => by
    have Z := smb_vl θ n z hz
    have e : FlatStep.pl ratR (vl ratR n z) p = (qm ratR (qm ratR (vl ratR n z p.1) (vl ratR n z p.2.1)) (qm ratR (qc ratR (vl ratR n z p.2.2.1)) (qc ratR (vl ratR n z p.2.2.2)))).w := by
      unfold FlatStep.pl
      rw [RectStokes.qm_assoc ratR (qm ratR (vl ratR n z p.1) (vl ratR n z p.2.1))]
    rw [e]
    exact word4 _ _ _ _ (ux z _) (ux z _) (uq' _ (ux z _)) (uq' _ (ux z _)) _ (Z _) (Z _) (Z _) (Z _))
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) ?_
  unfold SliceCut.df
  generalize sm ratR (FlatStep.pl ratR (vl ratR n z)) P = s
  generalize ratR.mul (cN ratR P.length) (dfc θ) = k
  generalize cN ratR P.length = c
  lib_ring

variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one)
  (M w : Nat) (hθ : ratR.mul (cN ratR w) θ = ratR.one) (hw : 16 * M ≤ w * w) (hf : Q) (h0 : ratO.le ratR.zero hf) (hf2 : ratR.add hf hf = ratR.one)

include ρ0 hρ hθ hw hf2 in
theorem sml : ratO.le (ratR.mul (cN ratR M) (ratR.mul ρ (ratR.mul (cN ratR P.length) (dfc θ)))) hf := by
  have a := BallNum.ww w θ hθ
  have b := to_sub ratR ratO _ _ (BallMass.cn_mo hw)
  rw [SU2CharExp.cN_mul ratR 16 M] at b
  have t0 := SphPos.sq0 θ
  have b1 := ratO.mul_nonneg _ _ b t0
  have r0 := ratO.mul_nonneg _ _ ρ0 (nn_add ratR ratO _ _ (cn0 P.length) (cn0 P.length))
  have c1 := ratO.mul_nonneg _ _ b1 r0
  have d1 := to_sub ratR ratO _ _ hρ
  refine CurlMove.half ratR ratO _ _ ?_
  rw [hf2]
  unfold dfc
  generalize cN ratR (w * w) = u at a b1 c1
  generalize ratR.mul θ θ = t at a b1 c1 ⊢
  generalize cN ratR 16 = s at b1 c1 ⊢
  generalize cN ratR P.length = p at c1 d1 r0 ⊢
  generalize cN ratR M = m at b1 c1 ⊢
  have e : ratR.mul (ratR.mul (ratR.add u (ratR.neg (ratR.mul s m))) t) (ratR.mul ρ (ratR.add p p)) =
      ratR.add (ratR.mul (ratR.mul u t) (ratR.mul ρ (ratR.add p p))) (ratR.neg (ratR.mul (ratR.mul (ratR.mul s m) t) (ratR.mul ρ (ratR.add p p)))) := by lib_ring
  rw [e, a] at c1
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ c1 d1) (by lib_ring)

include ρ0 hρ hθ hw h0 hf2 in
/-- **the cut-off at links near 1** -/
theorem gq_near (M' : Nat) (z : Cf ratR n) (hz : smb θ n z = true) : ratO.le hf (gq n P ρ M (M' + 1) z) := by
  have u0 := PolySg.uq_nn n P ρ ρ0 hρ z
  have u1 := PolySg.uq_le1 n P ρ ρ0 z
  have ql : ratO.le (ratR.add ratR.one (ratR.neg (gq n P ρ M (M' + 1) z))) (PolyCut.pw ratR (ratR.mul (cN ratR M) (ratR.add ratR.one (ratR.neg (uq n P ρ z)))) (M' + 1)) :=
    PolyCut.q_low ratR ratO one_nn _ u0 u1 M (M' + 1)
  have h1 : ratO.le hf ratR.one := of_cert ratR ratO _ _ _ h0 (by
    rw [← hf2]
    lib_ring)
  have cM := cn0 M
  have ht : ratO.le (ratR.mul (cN ratR M) (ratR.add ratR.one (ratR.neg (uq n P ρ z)))) hf := by
    refine ratO.le_trans _ _ _ ?_ (sml P θ ρ ρ0 hρ M w hθ hw hf hf2)
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ cM (ratO.mul_nonneg _ _ ρ0 (to_sub ratR ratO _ _ (df_near n P θ z hz)))) ?_
    unfold uq
    generalize SliceCut.df n P z = e
    generalize ratR.mul (cN ratR P.length) (dfc θ) = k
    generalize cN ratR M = c
    lib_ring
  have pm := PolyCut.pw_mo ratR ratO one_nn _ hf (ratO.mul_nonneg _ _ cM (to_sub ratR ratO _ _ u1)) ht (M' + 1)
  have p1 := ratO.mul_nonneg _ _ h0 (to_sub ratR ratO _ _ (BallMass.pw_l1 hf h0 h1 M'))
  have q := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ ql) (to_sub ratR ratO _ _ pm)) p1
  refine of_cert ratR ratO _ _ _ q ?_
  show ratR.add (gq n P ρ M (M' + 1) z) (ratR.neg hf) = ratR.add (ratR.add (ratR.add _ (ratR.neg (ratR.add ratR.one (ratR.neg (gq n P ρ M (M' + 1) z))))) (ratR.add (ratR.mul hf (PolyCut.pw ratR hf M')) (ratR.neg _))) (ratR.mul hf (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR hf M'))))
  generalize PolyCut.pw ratR (ratR.mul (cN ratR M) (ratR.add ratR.one (ratR.neg (uq n P ρ z)))) (M' + 1) = a1
  generalize PolyCut.pw ratR hf M' = a2
  generalize gq n P ρ M (M' + 1) z = g
  have e : ratR.neg hf = ratR.add hf (ratR.neg ratR.one) := by
    rw [← hf2]
    lib_ring
  rw [e]
  lib_ring
end

/-! ## the weight of the ball -/

/-- 513 (M + 1)² -/
def yy (M : Nat) : Q := ratR.mul (ratR.add ratR.one (ratR.add (cN ratR 256) (cN ratR 256))) (ratR.mul (cN ratR (M + 1)) (cN ratR (M + 1)))
/-- 4 y³ -/
def cM (M : Nat) : Q := ratR.mul (cN ratR 4) (ratR.mul (yy M) (ratR.mul (yy M) (yy M)))

theorem yy_nn (M : Nat) : ratO.le ratR.zero (yy M) :=
  ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ one_nn (nn_add ratR ratO _ _ (cn0 256) (cn0 256))) (ratO.mul_nonneg _ _ (cn0 _) (cn0 _))
theorem cM_nn (M : Nat) : ratO.le ratR.zero (cM M) := ratO.mul_nonneg _ _ (cn0 4) (ratO.mul_nonneg _ _ (yy_nn M) (ratO.mul_nonneg _ _ (yy_nn M) (yy_nn M)))

/-- as a constant times (M + 1)⁶ -/
theorem cM_pw (M : Nat) : cM M = ratR.mul (cM 0) (PolyCut.pw ratR (cN ratR (M + 1)) 6) := by
  show ratR.mul (cN ratR 4) (ratR.mul (yy M) (ratR.mul (yy M) (yy M))) = ratR.mul (ratR.mul (cN ratR 4) (ratR.mul (yy 0) (ratR.mul (yy 0) (yy 0))))
    (ratR.mul (cN ratR (M + 1)) (ratR.mul (cN ratR (M + 1)) (ratR.mul (cN ratR (M + 1)) (ratR.mul (cN ratR (M + 1)) (ratR.mul (cN ratR (M + 1)) (ratR.mul (cN ratR (M + 1)) ratR.one))))))
  unfold yy
  rw [show cN ratR (0 + 1) = ratR.one from SU2CharExp.cN_one ratR]
  generalize cN ratR (M + 1) = m
  generalize ratR.add ratR.one (ratR.add (cN ratR 256) (cN ratR 256)) = c
  generalize cN ratR 4 = d
  lib_ring

/-- the degree -/
def kk (M : Nat) : Nat := 4 * ((4 * (M + 1)) * (4 * (M + 1))) * 4

theorem kk_le (M : Nat) : ratO.le (cN ratR (kk M + kk M + 1)) (yy M) := by
  have e : kk M = 256 * ((M + 1) * (M + 1)) := by
    unfold kk
    lib_nat
  have e1 : cN ratR (kk M + kk M + 1) = ratR.add ratR.one (cN ratR (kk M + kk M)) := rfl
  rw [e1, SU2Char.cN_add, e, SU2CharExp.cN_mul ratR 256, SU2CharExp.cN_mul ratR (M + 1)]
  have m1 : ratO.le ratR.one (cN ratR (M + 1)) := of_cert ratR ratO _ _ _ (cn0 M) (by
    show ratR.add (ratR.add ratR.one (cN ratR M)) (ratR.neg ratR.one) = _
    lib_ring)
  have m2 := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (cn0 (M + 1)) (to_sub ratR ratO _ _ m1)) (to_sub ratR ratO _ _ m1)
  unfold yy
  generalize cN ratR (M + 1) = m at m2 ⊢
  generalize cN ratR 256 = c
  exact of_cert ratR ratO _ _ _ m2 (by lib_ring)

/-- the numbers of one link -/
theorem lk (z y c u : Q) (z0 : ratO.le ratR.zero z) (zy : ratO.le z y) (c0 : ratO.le ratR.zero c) (u0 : ratO.le ratR.zero u) (u1 : ratO.le u ratR.one)
    (b : ratO.le ratR.one (ratR.mul c (ratR.mul (ratR.mul z (ratR.mul z z)) (ratR.mul u u)))) : ratO.le ratR.one (ratR.mul (ratR.mul c (ratR.mul y (ratR.mul y y))) u) := by
  have y0 := ratO.le_trans _ _ _ z0 zy
  have s1 := PlaqMove.mul_sq ratR ratO _ _ _ _ z0 y0 zy zy
  have s2 := PlaqMove.mul_sq ratR ratO _ _ _ _ z0 (ratO.mul_nonneg _ _ y0 y0) zy s1
  have uu : ratO.le (ratR.mul u u) u := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ u0 (to_sub ratR ratO _ _ u1)) (by lib_ring)
  have s3 := PlaqMove.mul_sq ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ z0 (ratO.mul_nonneg _ _ z0 z0)) u0 s2 uu
  rw [ratR.mul_assoc]
  exact ratO.le_trans _ _ _ b (ExpProdTail.mul_le_l ratR ratO _ c0 s3)

theorem I_o (w1 : Un ratR → Q) (l1 : List (Un ratR)) : I ratR w1 l1 (fun _ => ratR.one) = sm ratR w1 l1 :=
  CellLoss.sm_cg ratR _ _ (fun u => (ratR.mul_comm _ _).trans (ratR.one_mul _)) l1

section
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one) (D : Nat) (hx : ChiExp.Exa w1 l1 D)
  (M : Nat) (hD : kk M + kk M ≤ D) (θ : Q) (hθ : ratR.mul (cN ratR (4 * (M + 1))) θ = ratR.one)

include w0 w11 hx hD hθ in
/-- **one link** -/
theorem link : ratO.le ratR.one (ratR.mul (cM M) (BallMass.mu1 w1 l1 θ)) := by
  obtain ⟨q, q0, hq, h14⟩ := BallNum.ball (4 * (M + 1)) (Nat.mul_le_mul (show 1 ≤ 4 by decide) (Nat.succ_le_succ (Nat.zero_le M))) θ hθ
  have b := BallMass.ball_lo w1 l1 D hx w11 w0 θ q q0 hq (kk M) hD h14
  have i0 : ∀ g : Un ratR, ratO.le ratR.zero (cond (s1b θ g.1) ratR.one ratR.zero) ∧ ratO.le (cond (s1b θ g.1) ratR.one ratR.zero) ratR.one := fun g => by
    cases s1b θ g.1 with
    | true => exact ⟨one_nn, ratO.le_refl _⟩
    | false => exact ⟨ratO.le_refl _, one_nn⟩
  have u0 : ratO.le ratR.zero (BallMass.mu1 w1 l1 θ) := I_nn ratR ratO _ _ w0 _ (fun g => (i0 g).1)
  have u1 : ratO.le (BallMass.mu1 w1 l1 θ) ratR.one := by
    refine ratO.le_trans _ _ _ (I_mo ratR ratO w1 l1 w0 _ (fun _ => ratR.one) (fun g => (i0 g).2)) (R2aAbs.leq ratR ratO _ _ ?_)
    rw [NaProd.I_k, show I ratR w1 l1 (fun _ => ratR.one) = ratR.one from (I_o w1 l1).trans w11]
    lib_ring
  exact lk _ _ _ _ (cn0 _) (kk_le M) (cn0 4) u0 u1 b

include w0 w11 hx hD hθ in
/-- **the configurations near 1** -/
theorem near : ∀ n, ratO.le ratR.one (ratR.mul (PolyCut.pw ratR (cM M) n) (mun θ w1 l1 n))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      rw [TrFloor.mun_0]
      exact (ratR.one_mul _).symm)
  | n + 1 => by
    rw [TrFloor.mun_s]
    have a := link w1 l1 w0 w11 D hx M hD θ hθ
    have b := near n
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm) (ratO.le_trans _ _ _ (PlaqMove.mul_sq ratR ratO _ _ _ _ one_nn (ratO.le_trans _ _ _ one_nn b) a b) (R2aAbs.leq ratR ratO _ _ ?_))
    show ratR.mul (ratR.mul (cM M) (BallMass.mu1 w1 l1 θ)) (ratR.mul (PolyCut.pw ratR (cM M) n) (mun θ w1 l1 n)) =
      ratR.mul (ratR.mul (cM M) (PolyCut.pw ratR (cM M) n)) (ratR.mul (BallMass.mu1 w1 l1 θ) (mun θ w1 l1 n))
    generalize cM M = c
    generalize BallMass.mu1 w1 l1 θ = u
    generalize mun θ w1 l1 n = v
    lib_ring
end

/-- the weight of the cut-off, h = 1/2 -/
theorem mass_h (hf : Q) (h0 : ratO.le ratR.zero hf) (hf2 : ratR.add hf hf = ratR.one) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one) (D : Nat) (hx : ChiExp.Exa w1 l1 D)
    (n : Nat) (P : List (Nat × Nat × Nat × Nat)) (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one)
    (M M' : Nat) (hD : kk M + kk M ≤ D) :
    ratO.le hf (ratR.mul (PolyCut.pw ratR (cM M) n) (I ratR (wn w1 n) (ln l1 n) (gq n P ρ M (M' + 1)))) := by
  obtain ⟨θ, _, hθ⟩ := SideBg.inv_ex (4 * (M + 1)) (Nat.mul_le_mul (show 1 ≤ 4 by decide) (Nat.succ_le_succ (Nat.zero_le M)))
  have hw : 16 * M ≤ (4 * (M + 1)) * (4 * (M + 1)) := by
    have e : (4 * (M + 1)) * (4 * (M + 1)) = 16 * ((M + 1) * (M + 1)) := by lib_nat
    rw [e]
    refine Nat.mul_le_mul (Nat.le_refl 16) (Nat.le_trans (Nat.le_succ M) ?_)
    have h := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le M)) (Nat.le_refl (M + 1))
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) h
  have a := near w1 l1 w0 w11 D hx M hD θ hθ n
  have g : ratO.le (ratR.mul hf (mun θ w1 l1 n)) (I ratR (wn w1 n) (ln l1 n) (gq n P ρ M (M' + 1))) := by
    unfold mun
    rw [← I_c]
    refine I_mo ratR ratO _ _ (wn_nn w1 w0 n) _ _ (fun z => ?_)
    unfold un
    cases h : smb θ n z with
    | true =>
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (gq_near n P θ ρ ρ0 hρ M _ hθ hw hf h0 hf2 M' z h)
      exact (ratR.mul_comm _ _).trans (ratR.one_mul _)
    | false =>
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (PolySg.gq_nn n P ρ ρ0 hρ M (M' + 1) z)
      show ratR.mul hf ratR.zero = ratR.zero
      lib_ring
  have c := ExpProdTail.mul_le_l ratR ratO _ (pw_nn _ (cM_nn M) n) g
  have b := ExpProdTail.mul_le_l ratR ratO _ h0 a
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ((ratR.one_mul _).symm.trans (ratR.mul_comm _ _))) (ratO.le_trans _ _ _ b (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) c))
  generalize PolyCut.pw ratR (cM M) n = p
  generalize mun θ w1 l1 n = v
  lib_ring

/-- **the weight of the cut-off** -/
theorem cut_mass (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one) (D : Nat) (hx : ChiExp.Exa w1 l1 D)
    (n : Nat) (P : List (Nat × Nat × Nat × Nat)) (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one)
    (M M' : Nat) (hD : kk M + kk M ≤ D) :
    ratO.le WedgeLoss.hf (ratR.mul (PolyCut.pw ratR (cM M) n) (I ratR (wn w1 n) (ln l1 n) (gq n P ρ M (M' + 1)))) :=
  mass_h WedgeLoss.hf StepPair.hf_nn WedgeLoss.hf2 w1 l1 w0 w11 D hx n P ρ ρ0 hρ M M' hD

end CutMass
#print axioms CutMass.df_near
#print axioms CutMass.sml
#print axioms CutMass.gq_near
#print axioms CutMass.yy_nn
#print axioms CutMass.cM_nn
#print axioms CutMass.cM_pw
#print axioms CutMass.kk_le
#print axioms CutMass.lk
#print axioms CutMass.I_o
#print axioms CutMass.link
#print axioms CutMass.near
#print axioms CutMass.mass_h
#print axioms CutMass.cut_mass
