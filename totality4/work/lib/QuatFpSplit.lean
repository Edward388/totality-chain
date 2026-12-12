/-
  lib/QuatFpSplit.lean — T46 shared library: every quaternion algebra (α, β) over F_p (α ≠ 0, p odd) splits
  (lib/FpNormSolve gives β = x² − α y²; lib/QuatAlgSplit gives the explicit map):
    quat_fp_split     ∃ x y, φ_(α,x,y) is multiplicative on (α, β) and det φ = reduced norm
    norm_zero_elt     u = (x, y, 1, 0) ≠ 0 has N(u) = 0
    zero_div          u ū = 0
    ternary_iso       X² − α Y² − β Z² = 0 at (x, y, 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FpNormSolve

namespace LibQuatFpSplit
open DetChain LibRing LibHamSplit LibHamSplitInj LibQuatAlg LibQuatAlgSplit

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Every quaternion algebra over F_p splits.** -/
theorem quat_fp_split (hK : NoZD K) (h10 : K.one ≠ K.zero) (m : Nat) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (α : R) (hα : α ≠ K.zero) (β : R) :
    ∃ x y : R, (∀ u v : Q4 R, phiAB K α x y (qmulAB K α β u v) = mmul K (phiAB K α x y u) (phiAB K α x y v)) ∧
      (∀ u : Q4 R, LibHamSplit.det2 K (phiAB K α x y u) = nrmAB K α β u) ∧
      K.add (K.mul x x) (K.neg (K.mul α (K.mul y y))) = β :=
  match LibFpNormSolve.norm_solve K k hp hc hK h10 m hk hall α hα β with
  | ⟨x, y, h⟩ => ⟨x, y, fun u v => by
      have e := phiAB_mul K α x y u v
      have hb : nb K α x y = β := h
      rw [hb] at e; exact e,
    fun u => by
      have e := det_phiAB K α x y u
      have hb : nb K α x y = β := h
      rw [hb] at e; exact e, h⟩

omit [DecidableEq R] in
theorem norm_zero_elt (h10 : K.one ≠ K.zero) (α β x y : R) (h : K.add (K.mul x x) (K.neg (K.mul α (K.mul y y))) = β) :
    (⟨x, y, K.one, K.zero⟩ : Q4 R) ≠ ⟨K.zero, K.zero, K.zero, K.zero⟩ ∧ nrmAB K α β ⟨x, y, K.one, K.zero⟩ = K.zero := by
  refine ⟨fun e => h10 (congrArg Q4.c e), ?_⟩
  show K.add (K.add (K.mul x x) (K.neg (K.mul α (K.mul y y)))) (K.add (K.neg (K.mul β (K.mul K.one K.one))) (K.mul (K.mul α β) (K.mul K.zero K.zero))) = K.zero
  rw [h]; lib_ring

omit [DecidableEq R] in
theorem zero_div (α β x y : R) (h : K.add (K.mul x x) (K.neg (K.mul α (K.mul y y))) = β) :
    qmulAB K α β ⟨x, y, K.one, K.zero⟩ (hconj K ⟨x, y, K.one, K.zero⟩) = ⟨K.zero, K.zero, K.zero, K.zero⟩ := by
  rw [qconjAB_mul]
  apply q4_ext
  · show K.add (K.add (K.mul x x) (K.neg (K.mul α (K.mul y y)))) (K.add (K.neg (K.mul β (K.mul K.one K.one))) (K.mul (K.mul α β) (K.mul K.zero K.zero))) = K.zero
    rw [h]; lib_ring
  · rfl
  · rfl
  · rfl

omit [DecidableEq R] in
theorem ternary_iso (α β x y : R) (h : K.add (K.mul x x) (K.neg (K.mul α (K.mul y y))) = β) :
    K.add (K.add (K.mul x x) (K.neg (K.mul α (K.mul y y)))) (K.neg (K.mul β (K.mul K.one K.one))) = K.zero := by
  rw [h]; lib_ring

end LibQuatFpSplit

#print axioms LibQuatFpSplit.quat_fp_split
#print axioms LibQuatFpSplit.norm_zero_elt
#print axioms LibQuatFpSplit.zero_div
#print axioms LibQuatFpSplit.ternary_iso
