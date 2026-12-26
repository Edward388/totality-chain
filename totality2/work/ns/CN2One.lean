/-
  ns/CN2One.lean — T37 goal G795cnB2-c5 (vi) (one Crank-Nicolson step on the planar basis exists): for a box
  radius R, viscosity nu >= 0, step tau >= 0, tolerance eps > 0 and data a that vanish off the box, are real,
  divergence free on the box and two-dimensional (TwoD a psi_a), there are coefficients c on the planar basis
  bE2 (H2 R) (two fields per planar half-mode along k-perp) whose field gives an eps-step
  CNStepE R nu tau eps a (aNext a (sfield (bE2 (H2 R)) c (nb2 (H2 R)))).
  The parameter choice of ns/CNOne.cn_one with nb (HB R), bB, bBl replaced by nb2 (H2 R), bB2, bBl2, fed to
  ns/CN2Half.cn_step_2d_in.
    cn_one_2d    the statement
  Lean 4 core plus ns/CNOne, ns/CN2Half. Proofs by hand.
-/
import ns.CNOne
import ns.CN2Half

namespace CN2One
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP GalerkinQ FlatV GalerkinCN CNZero DualSum
  DualM GridCN Open.NS AcuteSum HalfE HalfGram HalfGB MfieldReal Open.RQ Basis2D Half2GB Mfield2D Plane2DS
open CNHalfIn AcuteSum AcuteP RatModel CN2Half
open DualM GridCN Open.NS HalfE HalfGram HalfGB MfieldReal Open.RQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **One eps-step of Crank-Nicolson on the planar basis exists for two-dimensional data.** -/
theorem cn_one_2d (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hν : ratPos.nn ν) (hτ : ratPos.nn τ)
    (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V)
    (ha : ∀ k, inBox R k = false → a k = vz)
    (haR : ∀ k, vconj (a k) = a (kneg k)) (haD : ∀ k, inBox R k = true → kdot k (a k) = cz)
    (ψa : K3 → Cx) (haT : TwoD a ψa) :
    ∃ c : Nat → Q, CNStepE R ν τ ε a (aNext a (sfield (bE2 (H2 R)) c (nb2 (H2 R)))) := by
  -- the box radius rho
  obtain ⟨k0, d, hd, hk0⟩ := RatArch.rat_arch (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one))
  have hk0' : A (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one)) d = castN ratR k0 := hk0
  have hρ1 : 1 ≤ k0 + 1 := Nat.succ_le_succ (Nat.zero_le k0)
  have hr : ratPos.nn (castN ratR (k0 + 1)) := RatModel.nn_cast ratR ratCone (k0 + 1)
  -- the constants
  let C : Q := sumQ (fun q => CNOneA.cq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) (castN ratR (k0 + 1))) (nb2 (H2 R))
  have hcq : ∀ q, ratPos.nn (CNOneA.cq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) (castN ratR (k0 + 1))) := fun q =>
    CNOneA.cq_nn (nb2 (H2 R)) _ _ _ hr (fun i j => QAbs.abs_nn _) (fun i => QAbs.abs_nn _)
  have hC : ratPos.nn C := sum_nn _ (nb2 (H2 R)) (fun q _ => hcq q)
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  have hD : ratPos.nn (A C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_add _ _ hC (ratPos.nn_add _ _ h2 h2)
  have hn : ratPos.nn (castN ratR (nb2 (H2 R))) := RatModel.nn_cast ratR ratCone (nb2 (H2 R))
  have hw : ratPos.nn (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (castN ratR (nb2 (H2 R))) ratR.one)) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hn ex_one_nn)
  obtain ⟨k, c1, c2, c3⟩ := CNParam.choose (k0 + 1) hρ1 _ ε _ hw hD hε hε0
  have hh := CNParam.iv_nn k
  have hlam : ratPos.nn (A ratR.one ratR.zero) := RatModel.nn_cast ratR ratCone 1
  have hl0 : A ratR.one ratR.zero ≠ zeroQ := CNParam.cast_ne 0
  have hK := CNOne.hk_eq (k0 + 1) k
  have hcc : (k0 + 1) * (k + 1) + ((k0 + 1) * k + k0) + 1 = (k0 + 1) * (k + 1) + (k0 + 1) * (k + 1) := rfl
  refine CN2Half.cn_step_2d_in dec _ _ hcc (invQ (castN ratR (k + 1)))
    (M (A C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR (k + 1))))
    (M (invQ (castN ratR (k + 1))) (A C (A ratR.one ratR.one)))
    (A ratR.one ratR.zero) (A ratR.one ratR.zero)
    hh (ratPos.nn_mul _ _ hh (ratPos.nn_add _ _ hC h2)) (ratPos.nn_mul _ _ hD hh) hlam hl0 hlam hl0
    R ν τ ε hν hτ a ?_ ?_ ?_ ?_ ha haR haD ψa haT ?_
  · -- hLq
    intro q hq
    rw [hK, CNOneA.lq_eq]
    have t : ratPos.nn (A C (N (CNOneA.cq (nb2 (H2 R)) (bB2 R τ q) (bBl2 R ν τ q) (castN ratR (k0 + 1))))) :=
      CNOneA.term_le _ (nb2 (H2 R)) (fun i _ => hcq i) q hq
    generalize invQ (castN ratR (k + 1)) = h at hh ⊢
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ hh t)
  · -- hL
    generalize invQ (castN ratR (k + 1)) = h
    exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero
  · -- hρL
    rw [hK]
    exact c1
  · -- hgap
    rw [hK, CNOneA.sum_const]
    have er : castN ratR (k0 + 1) = A ratR.one (castN ratR k0) := rfl
    have hc0 : ratPos.nn (castN ratR k0) := RatModel.nn_cast ratR ratCone k0
    have hLn : ratPos.nn (M (A C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR (k + 1)))) :=
      ratPos.nn_mul _ _ hD hh
    rw [er] at c2 ⊢
    rw [← hk0'] at c2 hc0 ⊢
    generalize M (A C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR (k + 1))) = L at c2 hLn ⊢
    generalize lsumK (fun k => vdot (a k) (a k)) (box R) = S at c2 hc0 ⊢
    generalize castN ratR (nb2 (H2 R)) = cn at c2 hn ⊢
    exact PpLip.nn_eq (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
        (ratPos.nn_add _ _ (ratPos.nn_sq L) (ratPos.nn_sq (A (A S (A ratR.one ratR.one)) d))) hc0) hd) ex_one_nn) c2)
        (ratPos.nn_mul _ _ h2 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hn ex_one_nn)
          (ratPos.nn_mul _ _ hLn (ratPos.nn_add _ _ ex_one_nn hc0)))))
  · -- heps
    rw [CNOneA.sum_const, CNZero.two_eq]
    have el : ∀ L : Q, M L (invQ (A ratR.one ratR.zero)) = L := by
      intro L
      calc M L (invQ (A ratR.one ratR.zero)) = M L (M (A ratR.one ratR.zero) (invQ (A ratR.one ratR.zero))) := by
            generalize invQ (A ratR.one ratR.zero) = il; lib_ring
        _ = L := by rw [CNOne.lam_inv]; lib_ring
    rw [el]
    generalize M (A C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR (k + 1))) = L at c3 ⊢
    generalize castN ratR (nb2 (H2 R)) = cn at c3 hn ⊢
    exact PpLip.nn_eq (by lib_ring)
      (ratPos.nn_add _ _ c3 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_sq L)))

end CN2One

#print axioms CN2One.cn_one_2d
