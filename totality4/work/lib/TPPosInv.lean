/-
  lib/TPPosInv.lean — T46 shared library (G933): the coefficients of 1/(1 − Xᵐ) and 1/Π_{i<n}(1 − X^{i+1}) (= 1/(X;X)_n) are positive.

    CN_geom_m      the coefficients [m ∣ n] ∈ {0, 1} of (1 − Xᵐ)⁻¹ = Σ_k X^{mk} are in P
    CN_inv_qp      the coefficients of Π_{i<n} (1 − X^{i+1})⁻¹ are in P            (partition generating function 1/(q;q)_n)
  (inverse form build(um m) = 1 − Xᵐ of TPLambert.tinv_geom_m.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPPos
import lib.TPLambert

namespace LibTPPosInv
open DetChain LibRing LibTPoly LibTPInv LibTPLambert LibTPPos LibJTPFinite

variable {R : Type} (K : CRing R) (Q : Pos K) (N : Nat)

theorem CN_geom_m {m : Nat} (hm : 0 < m) : CN K Q N (tinv K N (build N (um K m))) := by
  intro d hd
  rw [coeff_tinv_geom_m K N hm d hd]
  unfold gm
  cases Nat.beq (LibMod.md m d) 0 with
  | true => exact Q.one
  | false => exact Q.zero

theorem CN_inv_qp : ∀ n, CN K Q N (prodF (tpR K N) (fun i => tinv K N (build N (um K (i + 1)))) n) :=
  CN_prodF K Q N _ (fun i => CN_geom_m K Q N (Nat.succ_pos i))

end LibTPPosInv

#print axioms LibTPPosInv.CN_geom_m
#print axioms LibTPPosInv.CN_inv_qp
