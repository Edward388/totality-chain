/-
  ns/CNOne.lean — T37 goal NS-CN1c-9e4j (3p) (one Crank-Nicolson step exists): for a box radius R, viscosity
  nu >= 0, step tau >= 0, tolerance eps > 0 and data a that vanish off the box, are real (a(-k) = conj a(k)) and
  divergence free on the box, there are coefficients c on the half-box basis whose field gives an eps-step
  CNStepE R nu tau eps a (aNext a (sfield (bE (HB R)) c (nb (HB R)))).
  Parameter choice for ns/CNHalfIn.cn_step_half_in: rho = k0 + 1 with rho >= |a|^2 + 2 (ns/RatArch.rat_arch),
  Cq = Lq / h (ns/CNOneA), Cmax = sum of the Cq, D = Cmax + 4, lam = e = 1, w = 4 (n + 1), h = 1/(k+1) from
  ns/CNParam.choose, Lp = h (Cmax + 2), L = D h, K = rho (k + 1) (so h K = rho), cc = 2K - 1.
    cast_mul     castN (a b) = castN a castN b
    hk_eq        h K = rho
    cn_one       the statement
  Lean 4 core plus ns/CNHalfIn, ns/CNParam, ns/CNOneA. Proofs by hand.
-/
import ns.CNHalfIn
import ns.CNParam
import ns.CNOneA
import hodge.PpLip

namespace CNOne
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP GalerkinQ FlatV GalerkinCN CNZero DualSum
open CNHalfIn AcuteSum AcuteP RatModel
open DualM GridCN Open.NS HalfE HalfGram HalfGB MfieldReal Open.RQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem cast_mul (a : Nat) : ∀ b, castN ratR (a * b) = M (castN ratR a) (castN ratR b)
  | 0 => by show ratR.zero = M (castN ratR a) ratR.zero; lib_ring
  | b + 1 => by
    show castN ratR (a * b + a) = M (castN ratR a) (A ratR.one (castN ratR b))
    rw [RatModel.cast_add, cast_mul a b]; lib_ring

/-- **h K = rho** for h = 1/(k+1), K = rho (k+1). -/
theorem hk_eq (ρ k : Nat) : M (invQ (castN ratR (k + 1))) (castN ratR (ρ * (k + 1))) = castN ratR ρ := by
  rw [cast_mul ρ (k + 1)]
  have e := CNParam.inv_one k
  generalize castN ratR (k + 1) = c at e ⊢
  generalize invQ c = ic at e ⊢
  calc M ic (M (castN ratR ρ) c) = M (castN ratR ρ) (M c ic) := by lib_ring
    _ = castN ratR ρ := by rw [e]; lib_ring

theorem lam_inv : M (A ratR.one ratR.zero) (invQ (A ratR.one ratR.zero)) = ratR.one := CNParam.inv_one 0

/-- **One eps-step of Crank-Nicolson on the half-box basis exists.** -/
theorem cn_one (dec : DecidableEq Kuhn10.Cfg) (R : Nat) (ν τ ε : Q) (hν : ratPos.nn ν) (hτ : ratPos.nn τ)
    (hε : ratPos.nn ε) (hε0 : ε ≠ zeroQ) (a : K3 → V)
    (ha : ∀ k, inBox R k = false → a k = vz)
    (haR : ∀ k, vconj (a k) = a (kneg k)) (haD : ∀ k, inBox R k = true → kdot k (a k) = cz) :
    ∃ c : Nat → Q, CNStepE R ν τ ε a (aNext a (sfield (bE (HB R)) c (nb (HB R)))) := by
  -- the box radius rho
  obtain ⟨k0, d, hd, hk0⟩ := RatArch.rat_arch (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one))
  have hk0' : A (A (lsumK (fun k => vdot (a k) (a k)) (box R)) (A ratR.one ratR.one)) d = castN ratR k0 := hk0
  have hρ1 : 1 ≤ k0 + 1 := Nat.succ_le_succ (Nat.zero_le k0)
  have hr : ratPos.nn (castN ratR (k0 + 1)) := RatModel.nn_cast ratR ratCone (k0 + 1)
  -- the constants
  let C : Q := AcuteSum.sumQ (fun q => CNOneA.cq (nb (HB R)) (bB R τ q) (bBl R ν τ q) (castN ratR (k0 + 1))) (nb (HB R))
  have hcq : ∀ q, ratPos.nn (CNOneA.cq (nb (HB R)) (bB R τ q) (bBl R ν τ q) (castN ratR (k0 + 1))) := fun q =>
    CNOneA.cq_nn (nb (HB R)) _ _ _ hr (fun i j => QAbs.abs_nn _) (fun i => QAbs.abs_nn _)
  have hC : ratPos.nn C := AcuteSum.sum_nn _ (nb (HB R)) (fun q _ => hcq q)
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  have hD : ratPos.nn (A C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_add _ _ hC (ratPos.nn_add _ _ h2 h2)
  have hn : ratPos.nn (castN ratR (nb (HB R))) := RatModel.nn_cast ratR ratCone (nb (HB R))
  have hw : ratPos.nn (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (castN ratR (nb (HB R))) ratR.one)) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hn ex_one_nn)
  obtain ⟨k, c1, c2, c3⟩ := CNParam.choose (k0 + 1) hρ1 _ ε _ hw hD hε hε0
  have hh := CNParam.iv_nn k
  have hlam : ratPos.nn (A ratR.one ratR.zero) := RatModel.nn_cast ratR ratCone 1
  have hl0 : A ratR.one ratR.zero ≠ zeroQ := CNParam.cast_ne 0
  have hK := hk_eq (k0 + 1) k
  have hcc : (k0 + 1) * (k + 1) + ((k0 + 1) * k + k0) + 1 = (k0 + 1) * (k + 1) + (k0 + 1) * (k + 1) := rfl
  refine cn_step_half_in dec _ _ hcc (invQ (castN ratR (k + 1)))
    (M (A C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR (k + 1))))
    (M (invQ (castN ratR (k + 1))) (A C (A ratR.one ratR.one)))
    (A ratR.one ratR.zero) (A ratR.one ratR.zero)
    hh (ratPos.nn_mul _ _ hh (ratPos.nn_add _ _ hC h2)) (ratPos.nn_mul _ _ hD hh) hlam hl0 hlam hl0
    R ν τ ε hν hτ a ?_ ?_ ?_ ?_ ha haR haD ?_
  · -- hLq
    intro q hq
    rw [hK, CNOneA.lq_eq]
    have t : ratPos.nn (A C (N (CNOneA.cq (nb (HB R)) (bB R τ q) (bBl R ν τ q) (castN ratR (k0 + 1))))) :=
      CNOneA.term_le _ (nb (HB R)) (fun i _ => hcq i) q hq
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
    generalize castN ratR (nb (HB R)) = cn at c2 hn ⊢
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
        _ = L := by rw [lam_inv]; lib_ring
    rw [el]
    generalize M (A C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (invQ (castN ratR (k + 1))) = L at c3 ⊢
    generalize castN ratR (nb (HB R)) = cn at c3 hn ⊢
    exact PpLip.nn_eq (by lib_ring)
      (ratPos.nn_add _ _ c3 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_sq L)))

end CNOne

#print axioms CNOne.cast_mul
#print axioms CNOne.hk_eq
#print axioms CNOne.lam_inv
#print axioms CNOne.cn_one
