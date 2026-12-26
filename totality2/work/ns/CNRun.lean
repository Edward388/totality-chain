/-
  ns/CNRun.lean — T37 goal NS-CN1c-9e4j (3q5) (the Crank-Nicolson step as a function, and runs): the parameters of
  ns/CNOne.cn_one written with explicit witnesses (rho = |num(|a|^2 + 2)| + 1 by CNParam.arch_w, the grid size
  kk = CNParam.kW), the size conditions as separate lemmas, the coefficients of the searched grid point
  (ns/CNStepOf.cnC) as data, and a run built by recursion on the time step from good data (zero off the box, real,
  divergence free on the box; ns/CNInv.next_half keeps them). No choice principle is used.
    k0, Cc, ww, kk, k0_eq, kk_eq     the explicit parameters
    p_lq, p_l, p_rl, p_gap, p_eps    the size conditions of ns/CNHalfIn.cn_step_half_in
    stepC, step_ok                   the step coefficients and the eps-step
    Good, nextG, run, run_ok         good data, the next state, the run and its steps
  Lean 4 core plus ns/CNOne, ns/CNStepOf, ns/CNInv. Proofs by hand.
-/
import ns.CNOne
import ns.CNStepOf
import ns.CNInv

namespace CNRun
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP GalerkinQ FlatV GalerkinCN CNZero DualSum
open CNHalfIn AcuteSum AcuteP HalfGram HalfGB Open.NS RatModel
open DualM GridCN HalfE MfieldReal Open.RQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- rho - 1 = |num(|a|^2 + 2)|. -/
def k0 (R : Nat) (a : K3 → V) : Nat := absN (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one)).num

theorem k0_eq (R : Nat) (a : K3 → V) : (k0 R a) = absN (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one)).num := rfl

/-- The constant C = sum of the Cq. -/
def Cc (R : Nat) (ν τ : Q) (a : K3 → V) : Q :=
  AcuteSum.sumQ (fun q => CNOneA.cq (nb (HB R)) (bB R τ q) (bBl R ν τ q) (castN ratR ((k0 R a) + 1))) (nb (HB R))

/-- w = 4 (n + 1). -/
def ww (R : Nat) : Q := M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (castN ratR (nb (HB R))) ratR.one)

/-- The grid size. -/
def kk (R : Nat) (ν τ ε : Q) (a : K3 → V) : Nat := CNParam.kW ((k0 R a) + 1) (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R)

theorem kk_eq (R : Nat) (ν τ ε : Q) (a : K3 → V) : (kk R ν τ ε a) = CNParam.kW ((k0 R a) + 1) (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R) := rfl

set_option linter.unusedVariables false in
theorem p_lq (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) :
    ∀ q, q < (nb (HB R)) → ratPos.nn (A (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (A (Cc R ν τ a) (A ratR.one ratR.one))) (N (A (GridPq.Lq (nb (HB R)) (bB R τ q) (bBl R ν τ q) (invQ (castN ratR ((kk R ν τ ε a) + 1))) (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((k0 R a) + 1) * ((kk R ν τ ε a) + 1))))) (A (invQ (castN ratR ((kk R ν τ ε a) + 1))) (invQ (castN ratR ((kk R ν τ ε a) + 1))))))) := by
  obtain ⟨d, hd, hk0'⟩ := CNParam.arch_w (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one))
  rw [← k0_eq] at hk0'
  have hρ1 : 1 ≤ (k0 R a) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hr : ratPos.nn (castN ratR ((k0 R a) + 1)) := RatModel.nn_cast ratR ratCone _
  have hcq : ∀ q, ratPos.nn (CNOneA.cq (nb (HB R)) (bB R τ q) (bBl R ν τ q) (castN ratR ((k0 R a) + 1))) := fun q =>
    CNOneA.cq_nn (nb (HB R)) _ _ _ hr (fun i j => QAbs.abs_nn _) (fun i => QAbs.abs_nn _)
  have hC : ratPos.nn (Cc R ν τ a) := sum_nn _ (nb (HB R)) (fun q _ => hcq q)
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  have hD : ratPos.nn (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_add _ _ hC (ratPos.nn_add _ _ h2 h2)
  have hn : ratPos.nn (castN ratR (nb (HB R))) := RatModel.nn_cast ratR ratCone _
  have hw : ratPos.nn (ww R) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hn ex_one_nn)
  have cw := CNParam.choose_w ((k0 R a) + 1) hρ1 (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R) hw hD hε hε0
  rw [← kk_eq] at cw
  obtain ⟨c1, c2, c3⟩ := cw
  have hh := CNParam.iv_nn (kk R ν τ ε a)
  have hK := CNOne.hk_eq ((k0 R a) + 1) (kk R ν τ ε a)
  intro q hq
  rw [hK, CNOneA.lq_eq]
  have t : ratPos.nn (A (Cc R ν τ a) (N (CNOneA.cq (nb (HB R)) (bB R τ q) (bBl R ν τ q) (castN ratR ((k0 R a) + 1))))) :=
    CNOneA.term_le _ (nb (HB R)) (fun i _ => hcq i) q hq
  generalize (invQ (castN ratR ((kk R ν τ ε a) + 1))) = hv at hh ⊢
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ hh t)

theorem p_l (R : Nat) (ν τ ε : Q) (a : K3 → V) :
    ratPos.nn (A (A (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (N (A (invQ (castN ratR ((kk R ν τ ε a) + 1))) (M (A ratR.one ratR.zero) (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (A (Cc R ν τ a) (A ratR.one ratR.one))))))) (N (invQ (castN ratR ((kk R ν τ ε a) + 1))))) := by
  generalize (invQ (castN ratR ((kk R ν τ ε a) + 1))) = hv
  exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero

set_option linter.unusedVariables false in
theorem p_rl (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) : ratPos.nn (A (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((k0 R a) + 1) * ((kk R ν τ ε a) + 1)))) (N (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))))) := by
  obtain ⟨d, hd, hk0'⟩ := CNParam.arch_w (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one))
  rw [← k0_eq] at hk0'
  have hρ1 : 1 ≤ (k0 R a) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hr : ratPos.nn (castN ratR ((k0 R a) + 1)) := RatModel.nn_cast ratR ratCone _
  have hcq : ∀ q, ratPos.nn (CNOneA.cq (nb (HB R)) (bB R τ q) (bBl R ν τ q) (castN ratR ((k0 R a) + 1))) := fun q =>
    CNOneA.cq_nn (nb (HB R)) _ _ _ hr (fun i j => QAbs.abs_nn _) (fun i => QAbs.abs_nn _)
  have hC : ratPos.nn (Cc R ν τ a) := sum_nn _ (nb (HB R)) (fun q _ => hcq q)
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  have hD : ratPos.nn (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_add _ _ hC (ratPos.nn_add _ _ h2 h2)
  have hn : ratPos.nn (castN ratR (nb (HB R))) := RatModel.nn_cast ratR ratCone _
  have hw : ratPos.nn (ww R) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hn ex_one_nn)
  have cw := CNParam.choose_w ((k0 R a) + 1) hρ1 (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R) hw hD hε hε0
  rw [← kk_eq] at cw
  obtain ⟨c1, c2, c3⟩ := cw
  have hh := CNParam.iv_nn (kk R ν τ ε a)
  have hK := CNOne.hk_eq ((k0 R a) + 1) (kk R ν τ ε a)
  rw [hK]
  exact c1

set_option linter.unusedVariables false in
theorem p_gap (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) :
    ratPos.nn (A (A (A
      (M (A ratR.one ratR.zero) (M (A (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((k0 R a) + 1) * ((kk R ν τ ε a) + 1)))) (N (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))))) (A (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((k0 R a) + 1) * ((kk R ν τ ε a) + 1)))) (N (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1))))))))
        (N (M (A ratR.one ratR.zero) (lsumK (fun k => vdot (a k) (a k)) (box R)))))
      (N (A (AcuteSum.sumQ (fun _ => M (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((k0 R a) + 1) * ((kk R ν τ ε a) + 1))))) (nb (HB R))) (AcuteSum.sumQ (fun _ => M (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (castN ratR (((k0 R a) + 1) * ((kk R ν τ ε a) + 1))))) (nb (HB R)))))) (N (A ratR.one ratR.zero))) := by
  obtain ⟨d, hd, hk0'⟩ := CNParam.arch_w (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one))
  rw [← k0_eq] at hk0'
  have hρ1 : 1 ≤ (k0 R a) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hr : ratPos.nn (castN ratR ((k0 R a) + 1)) := RatModel.nn_cast ratR ratCone _
  have hcq : ∀ q, ratPos.nn (CNOneA.cq (nb (HB R)) (bB R τ q) (bBl R ν τ q) (castN ratR ((k0 R a) + 1))) := fun q =>
    CNOneA.cq_nn (nb (HB R)) _ _ _ hr (fun i j => QAbs.abs_nn _) (fun i => QAbs.abs_nn _)
  have hC : ratPos.nn (Cc R ν τ a) := sum_nn _ (nb (HB R)) (fun q _ => hcq q)
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  have hD : ratPos.nn (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_add _ _ hC (ratPos.nn_add _ _ h2 h2)
  have hn : ratPos.nn (castN ratR (nb (HB R))) := RatModel.nn_cast ratR ratCone _
  have hw : ratPos.nn (ww R) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hn ex_one_nn)
  have cw := CNParam.choose_w ((k0 R a) + 1) hρ1 (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R) hw hD hε hε0
  rw [← kk_eq] at cw
  obtain ⟨c1, c2, c3⟩ := cw
  have hh := CNParam.iv_nn (kk R ν τ ε a)
  have hK := CNOne.hk_eq ((k0 R a) + 1) (kk R ν τ ε a)
  rw [hK, CNOneA.sum_const]
  have er : castN ratR ((k0 R a) + 1) = A ratR.one (castN ratR (k0 R a)) := rfl
  have hc0 : ratPos.nn (castN ratR (k0 R a)) := RatModel.nn_cast ratR ratCone _
  have hLn : ratPos.nn (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) := ratPos.nn_mul _ _ hD hh
  have ew : ww R = M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (castN ratR (nb (HB R))) ratR.one) := rfl
  rw [ew] at c2
  rw [er] at c2 ⊢
  rw [← hk0'] at c2 hc0 ⊢
  generalize (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) = L at c2 hLn ⊢
  generalize (lsumK (fun k => vdot (a k) (a k)) (box R)) = S at c2 hc0 ⊢
  generalize castN ratR (nb (HB R)) = cn at c2 hn ⊢
  exact PpLip.nn_eq (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
      (ratPos.nn_add _ _ (ratPos.nn_sq L) (ratPos.nn_sq (A (A S (A ratR.one ratR.one)) d))) hc0) hd) ex_one_nn) c2)
      (ratPos.nn_mul _ _ h2 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hn ex_one_nn)
        (ratPos.nn_mul _ _ hLn (ratPos.nn_add _ _ ex_one_nn hc0)))))

set_option linter.unusedVariables false in
theorem p_eps (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) :
    ratPos.nn (A ε (N (M (M (GalerkinQ.qI 2) (GalerkinQ.qI 2)) (AcuteSum.sumQ (fun _ => M (M (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (invQ (A ratR.one ratR.zero))) (M (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (invQ (A ratR.one ratR.zero)))) (nb (HB R)))))) := by
  obtain ⟨d, hd, hk0'⟩ := CNParam.arch_w (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one))
  rw [← k0_eq] at hk0'
  have hρ1 : 1 ≤ (k0 R a) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hr : ratPos.nn (castN ratR ((k0 R a) + 1)) := RatModel.nn_cast ratR ratCone _
  have hcq : ∀ q, ratPos.nn (CNOneA.cq (nb (HB R)) (bB R τ q) (bBl R ν τ q) (castN ratR ((k0 R a) + 1))) := fun q =>
    CNOneA.cq_nn (nb (HB R)) _ _ _ hr (fun i j => QAbs.abs_nn _) (fun i => QAbs.abs_nn _)
  have hC : ratPos.nn (Cc R ν τ a) := sum_nn _ (nb (HB R)) (fun q _ => hcq q)
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  have hD : ratPos.nn (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_add _ _ hC (ratPos.nn_add _ _ h2 h2)
  have hn : ratPos.nn (castN ratR (nb (HB R))) := RatModel.nn_cast ratR ratCone _
  have hw : ratPos.nn (ww R) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hn ex_one_nn)
  have cw := CNParam.choose_w ((k0 R a) + 1) hρ1 (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) ε (ww R) hw hD hε hε0
  rw [← kk_eq] at cw
  obtain ⟨c1, c2, c3⟩ := cw
  have hh := CNParam.iv_nn (kk R ν τ ε a)
  have hK := CNOne.hk_eq ((k0 R a) + 1) (kk R ν τ ε a)
  rw [CNOneA.sum_const, CNZero.two_eq]
  have ew : ww R = M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (castN ratR (nb (HB R))) ratR.one) := rfl
  rw [ew] at c3
  have el : ∀ L : Q, M L (invQ (A ratR.one ratR.zero)) = L := by
    intro L
    calc M L (invQ (A ratR.one ratR.zero)) = M L (M (A ratR.one ratR.zero) (invQ (A ratR.one ratR.zero))) := by
          generalize invQ (A ratR.one ratR.zero) = il; lib_ring
      _ = L := by rw [CNOne.lam_inv]; lib_ring
  rw [el]
  generalize (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) = L at c3 ⊢
  generalize castN ratR (nb (HB R)) = cn at c3 hn ⊢
  exact PpLip.nn_eq (by lib_ring)
    (ratPos.nn_add _ _ c3 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_sq L)))

theorem lam_nn : ratPos.nn (A ratR.one ratR.zero) := RatModel.nn_cast ratR ratCone 1
theorem lam_ne : (A ratR.one ratR.zero) ≠ zeroQ := CNParam.cast_ne 0

theorem c_nn (R : Nat) (ν τ : Q) (a : K3 → V) : ratPos.nn (Cc R ν τ a) :=
  AcuteSum.sum_nn _ (nb (HB R)) (fun _ _ => CNOneA.cq_nn (nb (HB R)) _ _ _ (RatModel.nn_cast ratR ratCone _)
    (fun _ _ => QAbs.abs_nn _) (fun _ => QAbs.abs_nn _))

/-- **The step coefficients as data.** -/
def stepC (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) (hν : ratPos.nn ν) (hτ : ratPos.nn τ) :
    {c : Nat → Q // ∀ q, q < (nb (HB R)) → Bd (Fq R ν τ a (bE (HB R)) (nb (HB R)) q c) (M (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (invQ (A ratR.one ratR.zero)))} :=
  CNStepOf.cnC dec (((k0 R a) + 1) * ((kk R ν τ ε a) + 1) + (((k0 R a) + 1) * (kk R ν τ ε a) + (k0 R a))) (((k0 R a) + 1) * ((kk R ν τ ε a) + 1)) (nb (HB R)) rfl (invQ (castN ratR ((kk R ν τ ε a) + 1))) (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (M (invQ (castN ratR ((kk R ν τ ε a) + 1))) (A (Cc R ν τ a) (A ratR.one ratR.one))) (A ratR.one ratR.zero) (A ratR.one ratR.zero)
    (CNParam.iv_nn _)
    (ratPos.nn_mul _ _ (CNParam.iv_nn _) (ratPos.nn_add _ _ (c_nn R ν τ a) (ratPos.nn_add _ _ ex_one_nn ex_one_nn)))
    (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (c_nn R ν τ a) (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
      (ratPos.nn_add _ _ ex_one_nn ex_one_nn))) (CNParam.iv_nn _))
    lam_nn lam_ne lam_nn lam_ne R ν τ hν hτ a (bE (HB R)) (hR_half R (nb (HB R))) (hdiv_half R (nb (HB R))) (hG_half R)
    (bB R τ) (bBl R ν τ)
    (fun q i j _ _ _ => LoClamp.abs_ge (bM R τ (box R) (bE (HB R)) q i j))
    (fun q i _ _ => LoClamp.abs_ge (lM ν τ (box R) (bE (HB R)) q i))
    (p_lq R ν τ ε hε hε0 a) (p_l R ν τ ε a) (p_rl R ν τ ε hε hε0 a) (p_gap R ν τ ε hε hε0 a)

/-- **The step is an eps-step.** -/
theorem step_ok (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V) (hν : ratPos.nn ν) (hτ : ratPos.nn τ)
    (ha : ∀ k, inBox R k = false → a k = vz)
    (haR : ∀ k, vconj (a k) = a (kneg k)) (haD : ∀ k, inBox R k = true → kdot k (a k) = cz) :
    CNStepE R ν τ ε a (aNext a (sfield (bE (HB R)) (stepC dec R ν τ ε hε hε0 a hν hτ).1 (nb (HB R)))) :=
  CNStepOf.cn_step_of (nb (HB R)) (M (A (Cc R ν τ a) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR ((kk R ν τ ε a) + 1)))) (A ratR.one ratR.zero) R ν τ ε a (bE (HB R)) _ (stepC dec R ν τ ε hε hε0 a hν hτ).2 ha
    (hs_half R (nb (HB R))) (MfieldReal.hpar_half R ν τ a haR haD) (p_eps R ν τ ε hε hε0 a)

/-- Good data: zero off the box, real, divergence free on the box. -/
def Good (R : Nat) (a : K3 → V) : Prop :=
  (∀ k, inBox R k = false → a k = vz) ∧ (∀ k, vconj (a k) = a (kneg k)) ∧
    (∀ k, inBox R k = true → kdot k (a k) = cz)

/-- The next good state. -/
def nextG (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (hν : ratPos.nn ν) (hτ : ratPos.nn τ)
    (g : {a : K3 → V // Good R a}) : {a : K3 → V // Good R a} :=
  ⟨aNext g.1 (sfield (bE (HB R)) (stepC dec R ν τ ε hε hε0 g.1 hν hτ).1 (nb (HB R))),
    CNInv.next_half R _ g.1 g.2.1 g.2.2.1 g.2.2.2⟩

/-- The run from good data. -/
def run (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (hν : ratPos.nn ν) (hτ : ratPos.nn τ)
    (g0 : {a : K3 → V // Good R a}) : Nat → {a : K3 → V // Good R a}
  | 0 => g0
  | t + 1 => nextG dec R ν τ ε hε hε0 hν hτ (run dec R ν τ ε hε hε0 hν hτ g0 t)

/-- **Every step of the run is an eps-step.** -/
theorem run_ok (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (hν : ratPos.nn ν) (hτ : ratPos.nn τ)
    (g0 : {a : K3 → V // Good R a}) (t : Nat) :
    CNStepE R ν τ ε (run dec R ν τ ε hε hε0 hν hτ g0 t).1 (run dec R ν τ ε hε hε0 hν hτ g0 (t + 1)).1 :=
  step_ok dec R ν τ ε hε hε0 _ hν hτ (run dec R ν τ ε hε hε0 hν hτ g0 t).2.1
    (run dec R ν τ ε hε hε0 hν hτ g0 t).2.2.1 (run dec R ν τ ε hε hε0 hν hτ g0 t).2.2.2

end CNRun

#print axioms CNRun.k0
#print axioms CNRun.k0_eq
#print axioms CNRun.Cc
#print axioms CNRun.ww
#print axioms CNRun.kk
#print axioms CNRun.kk_eq
#print axioms CNRun.p_lq
#print axioms CNRun.p_l
#print axioms CNRun.p_rl
#print axioms CNRun.p_gap
#print axioms CNRun.p_eps
#print axioms CNRun.lam_nn
#print axioms CNRun.lam_ne
#print axioms CNRun.c_nn
#print axioms CNRun.stepC
#print axioms CNRun.step_ok
#print axioms CNRun.Good
#print axioms CNRun.nextG
#print axioms CNRun.run
#print axioms CNRun.run_ok
