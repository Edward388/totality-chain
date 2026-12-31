/-
  lib/ProdId.lean — T46 shared library (G1101a): small Euler-product identities.

    qp_pm      (Y;Y)_m · Π_{i<m}(1 + Y^{i+1}) = (Y²;Y²)_m                (any commutative ring)
    psi_prod   ψ(Y)·(Y;Y) = (Y²;Y²)²   at a nilpotent Y (no 2-torsion)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsiProd
import lib.Phi27b

namespace LibProdId
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibPsiProd

variable {R : Type} (K : CRing R)

theorem qp_pm (Y : R) : ∀ m, K.mul (qp K Y m) (prodF K (fun i => K.add K.one (pw K Y (i + 1))) m) = qp K (pw K Y 2) m
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | m + 1 => by
    show K.mul (K.mul (qp K Y m) (sub K K.one (pw K Y (m + 1)))) (K.mul (prodF K (fun i => K.add K.one (pw K Y (i + 1))) m) (K.add K.one (pw K Y (m + 1))))
      = K.mul (qp K (pw K Y 2) m) (sub K K.one (pw K (pw K Y 2) (m + 1)))
    rw [← qp_pm Y m, LibMacMahon.pw_pw, show 2 * (m + 1) = (m + 1) + (m + 1) by lib_nat, LibLucasDbl.pw_add' K Y (m + 1) (m + 1)]
    show K.mul (K.mul _ (K.add K.one (K.neg _))) _ = K.mul _ (K.add K.one (K.neg _))
    lib_ring

section Psi
variable (r M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r + 1) = (tpR K M').zero)

include hY in
theorem tailY (t : Nat) : qp (tpR K M') Y (r + t) = qp (tpR K M') Y r :=
  LibJTPSum.qp_tail (tpR K M') Y r (LibPentSq.Y_nil' K r M' Y hY) t

include hY in
theorem tailY2 (t : Nat) : qp (tpR K M') (pw (tpR K M') Y 2) (r + t) = qp (tpR K M') (pw (tpR K M') Y 2) r :=
  LibJTPSum.qp_tail (tpR K M') (pw (tpR K M') Y 2) r (fun n hn => by
    rw [LibMacMahon.pw_pw]; exact LibPentSq.Y_nil' K r M' Y hY _ (Nat.lt_of_lt_of_le hn (by rw [show 2 * n = n + n by lib_nat]; exact Nat.le_add_right _ _))) t

theorem P_Y (m : Nat) : P (tpR K M') Y m ((tpR K M').mul Y (tpR K M').one) = prodF (tpR K M') (fun i => (tpR K M').add (tpR K M').one (pw (tpR K M') Y (i + 1))) m := by
  rw [P_eq_prodF]
  exact prodF_ext (tpR K M') _ _ (fun i => by show (tpR K M').add _ ((tpR K M').mul (pw (tpR K M') Y i) _) = (tpR K M').add _ ((tpR K M').mul (pw (tpR K M') Y i) Y); lib_ring) m

include hY in
/-- **ψ(Y)·(Y;Y) = (Y²;Y²)²** (division-free; all lengths ≥ r agree). -/
theorem psi_prod (hr : 1 ≤ r) (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) :
    (tpR K M').mul (qp (tpR K M') Y r) (sum (toSemi (tpR K M')) (fun k => pw (tpR K M') Y (tri (k + 1))) (rng (r + r + 2 + 1)))
      = (tpR K M').mul (qp (tpR K M') (pw (tpR K M') Y 2) r) (qp (tpR K M') (pw (tpR K M') Y 2) r) := by
  rw [← psi_subst K r M' Y hY hr h2, P_Y, P_Y]
  have e1 : qp (tpR K M') Y ((r + r + 2) + (r + r + 2)) = qp (tpR K M') Y (r + r + 2) := by
    rw [show (r + r + 2) + (r + r + 2) = r + (r + 2 + r + r + 2) by lib_nat, tailY K r M' Y hY, show r + r + 2 = r + (r + 2) by lib_nat, tailY K r M' Y hY]
  have e2 : qp (tpR K M') Y r = qp (tpR K M') Y (r + r + 1) := by rw [show r + r + 1 = r + (r + 1) by lib_nat, tailY K r M' Y hY]
  have q1 := qp_pm (tpR K M') Y (r + r + 2)
  have q2 := qp_pm (tpR K M') Y (r + r + 1)
  have t1 : qp (tpR K M') (pw (tpR K M') Y 2) (r + r + 2) = qp (tpR K M') (pw (tpR K M') Y 2) r := by
    rw [show r + r + 2 = r + (r + 2) by lib_nat, tailY2 K r M' Y hY]
  have t2 : qp (tpR K M') (pw (tpR K M') Y 2) (r + r + 1) = qp (tpR K M') (pw (tpR K M') Y 2) r := by
    rw [show r + r + 1 = r + (r + 1) by lib_nat, tailY2 K r M' Y hY]
  rw [t1] at q1; rw [t2] at q2
  rw [e1, e2]
  refine Eq.trans ?_ (congr (congrArg (tpR K M').mul q1) q2)
  lib_ring

end Psi

end LibProdId

#print axioms LibProdId.qp_pm
#print axioms LibProdId.psi_prod

#print axioms LibProdId.tailY
#print axioms LibProdId.tailY2
#print axioms LibProdId.P_Y
