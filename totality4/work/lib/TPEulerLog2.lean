/-
  lib/TPEulerLog2.lean — T46 shared library (G967): Euler derivative of the Euler product Π_{m≤n}(1 − Xᵐ).

    um_gm_one     (1 − Xᵐ)·(1 − Xᵐ)⁻¹ = 1   (build(um m)·build(gm m))
    dlt_euler     δ(Π_{j<n}(1 − X^{j+1})) = Π_{j<n}(1 − X^{j+1}) · Σ_{j<n} δ(1 − X^{j+1})(1 − X^{j+1})⁻¹
  (The coefficients are −σ₁ by TPEulerLog.euler_logder_sigma.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPEulerLog
import lib.TPLogDeriv

namespace LibTPEulerLog2
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibTPInv LibTPLambert LibTPDeriv LibTPLogDeriv LibJTPFinite

variable {R : Type} (K : CRing R) (N : Nat)

theorem um_gm_one (m : Nat) (hm : 0 < m) : (tpR K N).mul (build N (um K m)) (build N (gm K m)) = (tpR K N).one := by
  rw [← tinv_geom_m K N hm]
  exact mul_tinv K N _ (by rw [coeff_build K N _ 0 (Nat.zero_le N)]; exact um_zero K hm)

theorem dlt_euler (n : Nat) :
    dlt K N (prodF (tpR K N) (fun j => build N (um K (j + 1))) n)
      = (tpR K N).mul (prodF (tpR K N) (fun j => build N (um K (j + 1))) n)
          (sum (toSemi (tpR K N)) (fun j => (tpR K N).mul (dlt K N (build N (um K (j + 1)))) (build N (gm K (j + 1)))) (rng n)) :=
  dlt_prodF K N _ _ (fun j => um_gm_one K N (j + 1) (Nat.succ_pos j)) n

end LibTPEulerLog2

#print axioms LibTPEulerLog2.um_gm_one
#print axioms LibTPEulerLog2.dlt_euler
