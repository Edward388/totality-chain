/-
  lib/PentSq.lean — T46 shared library (G1100a): (Y;Y)² from the pentagonal theorem and the regrouped square.

  Y in R[X]/(X^{M'+1}) with Y^{r+1} = 0 (r ≥ 1), N = 2r+1:
    pent_zs    (Y;Y)_{3N} = Σ_{|j|≤N} (−1)ʲ Y^{p(j)}
    pent_sq    (Y;Y)_{3N}² = Σ_δ Y^{3δ²}·Σ_σ Y^{σ(3σ+1)} − Σ_δ Y^{3δ(δ+1)}·Σ_σ Y^{3σ²+4σ+2}    (δ ∈ [−N, N], σ ∈ [−2N, 2N])
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Psi3
import lib.PentSubst

namespace LibPentSq
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibCl6Term LibPent2Term LibPent2Split LibQBinom
  LibTPoly LibTPChar LibQPoch LibPentSubst

variable {R : Type} (K : CRing R) (r M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r + 1) = (tpR K M').zero)

include hY in
theorem Y_nil' : ∀ e, r < e → pw (tpR K M') Y e = (tpR K M').zero := by
  intro e he
  obtain ⟨t, ht⟩ := LibMacMahon.exists_add (Nat.succ_le_of_lt he)
  rw [ht, LibLucasDbl.pw_add' (tpR K M') Y (r + 1) t, hY]; lib_ring

include hY in
theorem pent_zs (hr : 1 ≤ r) :
    qp (tpR K M') Y ((r + r + 1) + (r + r + 1) + (r + r + 1))
      = zs (tpR K M') (fun j => (tpR K M').mul (sg (tpR K M') j) (pw (tpR K M') Y (C1 j))) (r + r + 1) := by
  rw [pent_subst K r M' Y hY hr, zs_halves]
  refine congr (congrArg (tpR K M').add (sum_ext (toSemi (tpR K M')) _ _ (fun k => by
    show (tpR K M').mul (pw (tpR K M') ((tpR K M').neg (tpR K M').one) k) (pw (tpR K M') Y (tri k + tri k + tri k + (k + k)))
      = (tpR K M').mul (pw (tpR K M') ((tpR K M').neg (tpR K M').one) k) (pw (tpR K M') Y (3 * tri k + 2 * k))
    rw [show tri k + tri k + tri k + (k + k) = 3 * tri k + 2 * k by lib_nat]) _)) ?_
  rw [sum_rng_succ (toSemi (tpR K M')) _ (r + r + 1)]
  have hz : (tpR K M').mul (pw (tpR K M') ((tpR K M').neg (tpR K M').one) (r + r + 1 + 1))
      (pw (tpR K M') Y (tri (r + r + 1 + 1) + tri (r + r + 1 + 1) + tri (r + r + 1 + 1) + (r + r + 1 + 1))) = (tpR K M').zero := by
    rw [Y_nil' K r M' Y hY _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by
      show r + 1 ≤ r + r + 1 + 1; rw [show r + r + 1 + 1 = (r + 1) + (r + 1) by lib_nat]; exact Nat.le_add_right _ _)) (Nat.le_add_left _ _))]
    lib_ring
  rw [hz]
  show (tpR K M').add _ (tpR K M').zero = _
  rw [show ∀ a : TP R M', (tpR K M').add a (tpR K M').zero = a from fun a => by lib_ring]
  exact (sum_ext (toSemi (tpR K M')) _ _ (fun k => by
    show (tpR K M').mul (pw (tpR K M') ((tpR K M').neg (tpR K M').one) (k + 1)) (pw (tpR K M') Y (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1)))
      = (tpR K M').mul (pw (tpR K M') ((tpR K M').neg (tpR K M').one) (k + 1)) (pw (tpR K M') Y (3 * tri (k + 1) + (k + 1)))
    rw [show tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1) = 3 * tri (k + 1) + (k + 1) by lib_nat]) _)

include hY in
/-- **(Y;Y)² regrouped.** -/
theorem pent_sq (hr : 1 ≤ r) :
    (tpR K M').mul (qp (tpR K M') Y ((r + r + 1) + (r + r + 1) + (r + r + 1))) (qp (tpR K M') Y ((r + r + 1) + (r + r + 1) + (r + r + 1)))
      = (tpR K M').add
          ((tpR K M').mul (zs (tpR K M') (fun d => pw (tpR K M') Y (3 * sqN d)) (r + r + 1)) (zs (tpR K M') (fun s => pw (tpR K M') Y (D0 s)) ((r + r + 1) + (r + r + 1))))
          ((tpR K M').neg ((tpR K M').mul (zs (tpR K M') (fun d => pw (tpR K M') Y (3 * prN d)) (r + r + 1)) (zs (tpR K M') (fun s => pw (tpR K M') Y (E1p s)) ((r + r + 1) + (r + r + 1))))) := by
  rw [pent_zs K r M' Y hY hr]
  rw [← pent2 (tpR K M') Y r (Y_nil' K r M' Y hY) (r + r + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by
    show r + 1 ≤ r + r + 1; rw [show r + r + 1 = (r + 1) + r by lib_nat]; exact Nat.le_add_right _ _))]
  unfold zs
  refine Eq.trans (sum_mul_sum (toSemi (tpR K M')) _ _ _ _) (sum_ext (toSemi (tpR K M')) _ _ (fun i => sum_ext (toSemi (tpR K M')) _ _ (fun i' => ?_) _) _)
  show (tpR K M').mul ((tpR K M').mul (sg (tpR K M') _) (pw (tpR K M') Y (C1 _))) ((tpR K M').mul (sg (tpR K M') _) (pw (tpR K M') Y (C1 _))) = H (tpR K M') Y _ _
  unfold H
  rw [LibLucasDbl.pw_add' (tpR K M') Y]
  lib_ring

end LibPentSq

#print axioms LibPentSq.pent_zs
#print axioms LibPentSq.pent_sq

#print axioms LibPentSq.Y_nil'
