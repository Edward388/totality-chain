/-
  ns/CN2Run.lean — T37 goal G795cnB2-c5 (vii) (two-dimensional runs as functions): the explicit parameters of
  ns/CNRun with the planar basis bE2 (H2 R) (nb2, bB2, bBl2 in place of nb, bB, bBl), the step coefficients of the
  searched grid point (ns/CNStepOf.cnC) as data, and a run built by recursion from good two-dimensional data
  (zero off the box, real, divergence free on the box, and u = k-perp psi for some psi vanishing off the plane
  k_3 = 0); the next state keeps all of these (ns/CNInv, ns/Basis2D, ns/Basis2DT.sfield_twoD, ns/Next2D.next_twoD).
    Cc, ww, kk, kk_eq                 the explicit parameters (k0 from ns/CNRun)
    p_lq, p_l, p_rl, p_gap, p_eps     the size conditions of ns/CN2Half.cn_step_2d_in
    stepC, step_ok                    the step coefficients and the eps-step
    Good2, psiNext, next_2d, nextG, run, run_ok   good two-dimensional data (a state with its stream coefficients),
                                                   the next state, the run and its steps
  Lean 4 core plus ns/CNRun, ns/CN2One, ns/Basis2DT, ns/Next2D. Proofs by hand.
-/
import ns.CNRun
import ns.CN2One
import ns.Basis2DT
import ns.Next2D

namespace CN2Run
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP GalerkinQ FlatV GalerkinCN CNZero DualSum
  DualM GridCN Open.NS AcuteSum HalfE HalfGram HalfGB MfieldReal Open.RQ Basis2D Half2GB Mfield2D Plane2DS
open CNHalfIn AcuteSum AcuteP HalfGram HalfGB Open.NS RatModel CN2Half
open DualM GridCN HalfE MfieldReal Open.RQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The constant C = sum of the Cq. -/
def Cc (R : Nat) (ν τ : Q) (a : K3 → V) : Q :=
  AcuteSum.sumQ (fun q => CNOneA.cq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) (castN ratR ((CNRun.k0 R a) + 1))) (nb2 (H2 R))

/-- w = 4 (n + 1). -/
def ww (R : Nat) : Q := M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (castN ratR (nb2 (H2 R))) ratR.one)

/-- The grid size. -/
def kk (R : Nat) (ν τ ε : Q) (a : K3 → V) : Nat := CNParam.kW ((CNRun.k0 R a) + 1) (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R)

theorem kk_eq (R : Nat) (ν τ ε : Q) (a : K3 → V) : (kk R ν τ ε a) = CNParam.kW ((CNRun.k0 R a) + 1) (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R) := rfl

set_option linter.unusedVariables false in
theorem p_lq (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) :
    ∀ q, q < (nb2 (H2 R)) → ratPos.nn (A (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (A (Cc R ν τ a) (A ratR.one ratR.one))) (N (A (GridPq.Lq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) (invQ (castN ratR ((kk R ν τ ε a) + 1))) (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((CNRun.k0 R a) + 1) * ((kk R ν τ ε a) + 1))))) (A (invQ (castN ratR ((kk R ν τ ε a) + 1))) (invQ (castN ratR ((kk R ν τ ε a) + 1))))))) := by
  obtain ⟨d, hd, hk0'⟩ := CNParam.arch_w (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one))
  rw [← CNRun.k0_eq] at hk0'
  have hρ1 : 1 ≤ (CNRun.k0 R a) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hr : ratPos.nn (castN ratR ((CNRun.k0 R a) + 1)) := RatModel.nn_cast ratR ratCone _
  have hcq : ∀ q, ratPos.nn (CNOneA.cq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) (castN ratR ((CNRun.k0 R a) + 1))) := fun q =>
    CNOneA.cq_nn (nb2 (H2 R)) _ _ _ hr (fun i j => QAbs.abs_nn _) (fun i => QAbs.abs_nn _)
  have hC : ratPos.nn (Cc R ν τ a) := AcuteSum.sum_nn _ (nb2 (H2 R)) (fun q _ => hcq q)
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  have hD : ratPos.nn (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_add _ _ hC (ratPos.nn_add _ _ h2 h2)
  have hn : ratPos.nn (castN ratR (nb2 (H2 R))) := RatModel.nn_cast ratR ratCone _
  have hw : ratPos.nn (ww R) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hn ex_one_nn)
  have cw := CNParam.choose_w ((CNRun.k0 R a) + 1) hρ1 (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R) hw hD hε hε0
  rw [← kk_eq] at cw
  obtain ⟨c1, c2, c3⟩ := cw
  have hh := CNParam.iv_nn (kk R ν τ ε a)
  have hK := CNOne.hk_eq ((CNRun.k0 R a) + 1) (kk R ν τ ε a)
  intro q hq
  rw [hK, CNOneA.lq_eq]
  have t : ratPos.nn (A (Cc R ν τ a) (N (CNOneA.cq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) (castN ratR ((CNRun.k0 R a) + 1))))) :=
    CNOneA.term_le _ (nb2 (H2 R)) (fun i _ => hcq i) q hq
  generalize (invQ (castN ratR ((kk R ν τ ε a) + 1))) = hv at hh ⊢
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ hh t)

theorem p_l (R : Nat) (ν τ ε : Q) (a : K3 → V) :
    ratPos.nn (A (A (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (N (A (invQ (castN ratR ((kk R ν τ ε a) + 1))) (M (A ratR.one ratR.zero) (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (A (Cc R ν τ a) (A ratR.one ratR.one))))))) (N (invQ (castN ratR ((kk R ν τ ε a) + 1))))) := by
  generalize (invQ (castN ratR ((kk R ν τ ε a) + 1))) = hv
  exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero

set_option linter.unusedVariables false in
theorem p_rl (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) : ratPos.nn (A (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((CNRun.k0 R a) + 1) * ((kk R ν τ ε a) + 1)))) (N (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))))) := by
  obtain ⟨d, hd, hk0'⟩ := CNParam.arch_w (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one))
  rw [← CNRun.k0_eq] at hk0'
  have hρ1 : 1 ≤ (CNRun.k0 R a) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hr : ratPos.nn (castN ratR ((CNRun.k0 R a) + 1)) := RatModel.nn_cast ratR ratCone _
  have hcq : ∀ q, ratPos.nn (CNOneA.cq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) (castN ratR ((CNRun.k0 R a) + 1))) := fun q =>
    CNOneA.cq_nn (nb2 (H2 R)) _ _ _ hr (fun i j => QAbs.abs_nn _) (fun i => QAbs.abs_nn _)
  have hC : ratPos.nn (Cc R ν τ a) := AcuteSum.sum_nn _ (nb2 (H2 R)) (fun q _ => hcq q)
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  have hD : ratPos.nn (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_add _ _ hC (ratPos.nn_add _ _ h2 h2)
  have hn : ratPos.nn (castN ratR (nb2 (H2 R))) := RatModel.nn_cast ratR ratCone _
  have hw : ratPos.nn (ww R) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hn ex_one_nn)
  have cw := CNParam.choose_w ((CNRun.k0 R a) + 1) hρ1 (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R) hw hD hε hε0
  rw [← kk_eq] at cw
  obtain ⟨c1, c2, c3⟩ := cw
  have hh := CNParam.iv_nn (kk R ν τ ε a)
  have hK := CNOne.hk_eq ((CNRun.k0 R a) + 1) (kk R ν τ ε a)
  rw [hK]
  exact c1

set_option linter.unusedVariables false in
theorem p_gap (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) :
    ratPos.nn (A (A (A
      (M (A ratR.one ratR.zero) (M (A (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((CNRun.k0 R a) + 1) * ((kk R ν τ ε a) + 1)))) (N (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))))) (A (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((CNRun.k0 R a) + 1) * ((kk R ν τ ε a) + 1)))) (N (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1))))))))
        (N (M (A ratR.one ratR.zero) (lsumK (fun k => vdot (a k) (a k)) (box R)))))
      (N (A (AcuteSum.sumQ (fun _ => M (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((CNRun.k0 R a) + 1) * ((kk R ν τ ε a) + 1))))) (nb2 (H2 R))) (AcuteSum.sumQ (fun _ => M (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((CNRun.k0 R a) + 1) * ((kk R ν τ ε a) + 1))))) (nb2 (H2 R)))))) (N (A ratR.one ratR.zero))) := by
  obtain ⟨d, hd, hk0'⟩ := CNParam.arch_w (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one))
  rw [← CNRun.k0_eq] at hk0'
  have hρ1 : 1 ≤ (CNRun.k0 R a) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hr : ratPos.nn (castN ratR ((CNRun.k0 R a) + 1)) := RatModel.nn_cast ratR ratCone _
  have hcq : ∀ q, ratPos.nn (CNOneA.cq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) (castN ratR ((CNRun.k0 R a) + 1))) := fun q =>
    CNOneA.cq_nn (nb2 (H2 R)) _ _ _ hr (fun i j => QAbs.abs_nn _) (fun i => QAbs.abs_nn _)
  have hC : ratPos.nn (Cc R ν τ a) := AcuteSum.sum_nn _ (nb2 (H2 R)) (fun q _ => hcq q)
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  have hD : ratPos.nn (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_add _ _ hC (ratPos.nn_add _ _ h2 h2)
  have hn : ratPos.nn (castN ratR (nb2 (H2 R))) := RatModel.nn_cast ratR ratCone _
  have hw : ratPos.nn (ww R) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hn ex_one_nn)
  have cw := CNParam.choose_w ((CNRun.k0 R a) + 1) hρ1 (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R) hw hD hε hε0
  rw [← kk_eq] at cw
  obtain ⟨c1, c2, c3⟩ := cw
  have hh := CNParam.iv_nn (kk R ν τ ε a)
  have hK := CNOne.hk_eq ((CNRun.k0 R a) + 1) (kk R ν τ ε a)
  rw [hK, CNOneA.sum_const]
  have er : castN ratR ((CNRun.k0 R a) + 1) = A ratR.one (castN ratR (CNRun.k0 R a)) := rfl
  have hc0 : ratPos.nn (castN ratR (CNRun.k0 R a)) := RatModel.nn_cast ratR ratCone _
  have hLn : ratPos.nn (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) := ratPos.nn_mul _ _ hD hh
  have ew : ww R = M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (castN ratR (nb2 (H2 R))) ratR.one) := rfl
  rw [ew] at c2
  rw [er] at c2 ⊢
  rw [← hk0'] at c2 hc0 ⊢
  generalize (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) = L at c2 hLn ⊢
  generalize (lsumK (fun k => vdot (a k) (a k)) (box R)) = S at c2 hc0 ⊢
  generalize castN ratR (nb2 (H2 R)) = cn at c2 hn ⊢
  exact PpLip.nn_eq (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
      (ratPos.nn_add _ _ (ratPos.nn_sq L) (ratPos.nn_sq (A (A S (A ratR.one ratR.one)) d))) hc0) hd) ex_one_nn) c2)
      (ratPos.nn_mul _ _ h2 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hn ex_one_nn)
        (ratPos.nn_mul _ _ hLn (ratPos.nn_add _ _ ex_one_nn hc0)))))

set_option linter.unusedVariables false in
theorem p_eps (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) :
    ratPos.nn (A ε (N (M (M (GalerkinQ.qI 2) (GalerkinQ.qI 2)) (AcuteSum.sumQ (fun _ => M (M (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (invQ (A ratR.one ratR.zero))) (M (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (invQ (A ratR.one ratR.zero)))) (nb2 (H2 R)))))) := by
  obtain ⟨d, hd, hk0'⟩ := CNParam.arch_w (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one))
  rw [← CNRun.k0_eq] at hk0'
  have hρ1 : 1 ≤ (CNRun.k0 R a) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hr : ratPos.nn (castN ratR ((CNRun.k0 R a) + 1)) := RatModel.nn_cast ratR ratCone _
  have hcq : ∀ q, ratPos.nn (CNOneA.cq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) (castN ratR ((CNRun.k0 R a) + 1))) := fun q =>
    CNOneA.cq_nn (nb2 (H2 R)) _ _ _ hr (fun i j => QAbs.abs_nn _) (fun i => QAbs.abs_nn _)
  have hC : ratPos.nn (Cc R ν τ a) := AcuteSum.sum_nn _ (nb2 (H2 R)) (fun q _ => hcq q)
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  have hD : ratPos.nn (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_add _ _ hC (ratPos.nn_add _ _ h2 h2)
  have hn : ratPos.nn (castN ratR (nb2 (H2 R))) := RatModel.nn_cast ratR ratCone _
  have hw : ratPos.nn (ww R) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hn ex_one_nn)
  have cw := CNParam.choose_w ((CNRun.k0 R a) + 1) hρ1 (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R) hw hD hε hε0
  rw [← kk_eq] at cw
  obtain ⟨c1, c2, c3⟩ := cw
  have hh := CNParam.iv_nn (kk R ν τ ε a)
  have hK := CNOne.hk_eq ((CNRun.k0 R a) + 1) (kk R ν τ ε a)
  rw [CNOneA.sum_const, CNZero.two_eq]
  have el : ∀ L : Q, M L (invQ (A ratR.one ratR.zero)) = L := by
    intro L
    calc M L (invQ (A ratR.one ratR.zero)) = M L (M (A ratR.one ratR.zero) (invQ (A ratR.one ratR.zero))) := by
          generalize invQ (A ratR.one ratR.zero) = il; lib_ring
      _ = L := by rw [CNOne.lam_inv]; lib_ring
  have ew : ww R = M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (castN ratR (nb2 (H2 R))) ratR.one) := rfl
  rw [ew] at c3
  rw [el]
  generalize (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) = L at c3 ⊢
  generalize castN ratR (nb2 (H2 R)) = cn at c3 hn ⊢
  exact PpLip.nn_eq (by lib_ring)
    (ratPos.nn_add _ _ c3 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_sq L)))


theorem c_nn (R : Nat) (ν τ : Q) (a : K3 → V) : ratPos.nn (Cc R ν τ a) :=
  AcuteSum.sum_nn _ (nb2 (H2 R)) (fun _ _ => CNOneA.cq_nn (nb2 (H2 R)) _ _ _ (RatModel.nn_cast ratR ratCone _)
    (fun _ _ => QAbs.abs_nn _) (fun _ => QAbs.abs_nn _))

/-- **The step coefficients as data.** -/
def stepC (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) (hν : ratPos.nn ν) (hτ : ratPos.nn τ) :
    {c : Nat → Q // ∀ q, q < (nb2 (H2 R)) → Bd (Fq R ν τ a (bE2 (H2 R)) (nb2 (H2 R)) q c) (M (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (invQ (A ratR.one ratR.zero)))} :=
  CNStepOf.cnC dec (((CNRun.k0 R a) + 1) * ((kk R ν τ ε a) + 1) + (((CNRun.k0 R a) + 1) * (kk R ν τ ε a) + (CNRun.k0 R a))) (((CNRun.k0 R a) + 1) * ((kk R ν τ ε a) + 1)) (nb2 (H2 R)) rfl (invQ (castN ratR ((kk R ν τ ε a) + 1))) (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (A (Cc R ν τ a) (A ratR.one ratR.one))) (A ratR.one ratR.zero) (A ratR.one ratR.zero)
    (CNParam.iv_nn _)
    (ratPos.nn_mul _ _ (CNParam.iv_nn _) (ratPos.nn_add _ _ (c_nn R ν τ a) (ratPos.nn_add _ _ ex_one_nn ex_one_nn)))
    (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (c_nn R ν τ a) (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
      (ratPos.nn_add _ _ ex_one_nn ex_one_nn))) (CNParam.iv_nn _))
    CNRun.lam_nn CNRun.lam_ne CNRun.lam_nn CNRun.lam_ne R ν τ hν hτ a (bE2 (H2 R)) (hR_bE2 (H2 R) (h2_neg R) (nb2 (H2 R))) (hdiv_bE2 (H2 R) (nb2 (H2 R))) (hG2 R)
    (bB2 R τ) (bBl2 R ν τ)
    (fun q i j _ _ _ => LoClamp.abs_ge (bM R τ (box R) (bE2 (H2 R)) q i j))
    (fun q i _ _ => LoClamp.abs_ge (lM ν τ (box R) (bE2 (H2 R)) q i))
    (p_lq R ν τ ε hε hε0 a) (p_l R ν τ ε a) (p_rl R ν τ ε hε hε0 a) (p_gap R ν τ ε hε hε0 a)

/-- **The step is an eps-step.** -/
theorem step_ok (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) (hν : ratPos.nn ν) (hτ : ratPos.nn τ)
    (ha : ∀ k, inBox R k = false → a k = vz)
    (haR : ∀ k, vconj (a k) = a (kneg k)) (haD : ∀ k, inBox R k = true → kdot k (a k) = cz)
    (ψa : K3 → Cx) (haT : TwoD a ψa) :
    CNStepE R ν τ ε a (aNext a (sfield (bE2 (H2 R)) (stepC dec R ν τ ε hε hε0 a hν hτ).1 (nb2 (H2 R)))) :=
  CNStepOf.cn_step_of (nb2 (H2 R)) (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (A ratR.one ratR.zero) R ν τ ε a (bE2 (H2 R)) _ (stepC dec R ν τ ε hε hε0 a hν hτ).2 ha
    (hs_bE2 R (H2 R) (fun h hh => (h2_mem R h hh).1) (nb2 (H2 R))) (hpar2 R ν τ a ψa haR haD haT) (p_eps R ν τ ε hε hε0 a)

/-- Good two-dimensional data: a state with its stream coefficients. -/
def Good2 (R : Nat) (p : (K3 → V) × (K3 → Cx)) : Prop :=
  CNRun.Good R p.1 ∧ TwoD p.1 p.2

/-- The stream coefficients of the next state. -/
def psiNext (R : Nat) (c : Nat → Q) (ψ : K3 → Cx) : K3 → Cx :=
  fun q => cadd (csc (GalerkinQ.qI 2) (Basis2DT.psiS (H2 R) c (nb2 (H2 R)) q)) (csc (negQ oneQ) (ψ q))

/-- **The CN step on the planar basis keeps good two-dimensional data.** -/
theorem next_2d (R : Nat) (c : Nat → Q) (p : (K3 → V) × (K3 → Cx)) (h : Good2 R p) :
    Good2 R (aNext p.1 (sfield (bE2 (H2 R)) c (nb2 (H2 R))), psiNext R c p.2) := by
  obtain ⟨⟨ha, haR, haD⟩, hψ⟩ := h
  exact ⟨⟨fun k hk => CNInv.next_box _ _ k (ha k hk) (hs_bE2 R (H2 R) (fun h hh => (h2_mem R h hh).1) _ c k hk),
    fun k => CNInv.next_real _ _ k (haR k) (hR_bE2 (H2 R) (h2_neg R) _ c k),
    fun k hk => CNInv.next_div _ _ k (haD k hk) (hdiv_bE2 (H2 R) _ c k)⟩,
    Next2D.next_twoD p.1 _ p.2 _ hψ (Basis2DT.sfield_twoD (H2 R) (h2_neg R) (h2_pl R) c (nb2 (H2 R)))⟩

/-- The next good two-dimensional state. -/
def nextG (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (hν : ratPos.nn ν) (hτ : ratPos.nn τ)
    (g : {p : (K3 → V) × (K3 → Cx) // Good2 R p}) : {p : (K3 → V) × (K3 → Cx) // Good2 R p} :=
  ⟨(aNext g.1.1 (sfield (bE2 (H2 R)) (stepC dec R ν τ ε hε hε0 g.1.1 hν hτ).1 (nb2 (H2 R))),
     psiNext R (stepC dec R ν τ ε hε hε0 g.1.1 hν hτ).1 g.1.2), next_2d R _ g.1 g.2⟩

/-- The run from good two-dimensional data. -/
def run (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (hν : ratPos.nn ν) (hτ : ratPos.nn τ)
    (g0 : {p : (K3 → V) × (K3 → Cx) // Good2 R p}) : Nat → {p : (K3 → V) × (K3 → Cx) // Good2 R p}
  | 0 => g0
  | t + 1 => nextG dec R ν τ ε hε hε0 hν hτ (run dec R ν τ ε hε hε0 hν hτ g0 t)

/-- **Every step of the two-dimensional run is an eps-step.** -/
theorem run_ok (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (hν : ratPos.nn ν) (hτ : ratPos.nn τ)
    (g0 : {p : (K3 → V) × (K3 → Cx) // Good2 R p}) (t : Nat) :
    CNStepE R ν τ ε (run dec R ν τ ε hε hε0 hν hτ g0 t).1.1 (run dec R ν τ ε hε hε0 hν hτ g0 (t + 1)).1.1 := by
  obtain ⟨⟨ha, haR, haD⟩, hψ⟩ := (run dec R ν τ ε hε hε0 hν hτ g0 t).2
  exact step_ok dec R ν τ ε hε hε0 _ hν hτ ha haR haD _ hψ

end CN2Run

#print axioms CN2Run.Cc
#print axioms CN2Run.ww
#print axioms CN2Run.kk
#print axioms CN2Run.kk_eq
#print axioms CN2Run.p_lq
#print axioms CN2Run.p_l
#print axioms CN2Run.p_rl
#print axioms CN2Run.p_gap
#print axioms CN2Run.p_eps
#print axioms CN2Run.c_nn
#print axioms CN2Run.stepC
#print axioms CN2Run.step_ok
#print axioms CN2Run.Good2
#print axioms CN2Run.psiNext
#print axioms CN2Run.next_2d
#print axioms CN2Run.nextG
#print axioms CN2Run.run
#print axioms CN2Run.run_ok
