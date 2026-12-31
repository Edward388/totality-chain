/-
  lib/PsiProd.lean — T46 shared library (G1095a): Ramanujan's ψ(Y) = Σ_{k≥0} Y^{k(k+1)/2} in product form, at a substituted variable.

  Y in R[X]/(X^{M'+1}) with Y^{r+1} = 0 (r ≥ 1), N = 2r + 2, R without 2-torsion:
    psi_subst   (Y;Y)_{2N} · P(Y, N, Y) · P(Y, N−1, Y) = Σ_{k≤N} Y^{k(k+1)/2}        (P(x, m, t) = Π_{i<m}(1 + xⁱt), so P(Y,m,Y) = Π_{i<m}(1 + Y^{i+1}))
  i.e. ψ(Y) = (Y;Y)_∞ (−Y;Y)_∞² = (Y²;Y²)²/(Y;Y). From ShiftZWSubst.shift_subst at c = c' = 1 (both sides carry the factor 1 + 1).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ShiftZWSubst
import lib.QuintCancel

namespace LibPsiProd
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibShiftZWSubst LibQuintCancel

variable {R : Type} (K : CRing R) (r M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r + 1) = (tpR K M').zero)

theorem pw_one'' : ∀ k, pw (tpR K M') (tpR K M').one k = (tpR K M').one
  | 0 => rfl
  | k + 1 => by show (tpR K M').mul (pw (tpR K M') (tpR K M').one k) (tpR K M').one = _; rw [pw_one'' k]; lib_ring

include hY in
theorem psi_subst (hr : 1 ≤ r) (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) :
    (tpR K M').mul (qp (tpR K M') Y ((r + r + 2) + (r + r + 2)))
      ((tpR K M').mul (P (tpR K M') Y (r + r + 2) ((tpR K M').mul Y (tpR K M').one)) (P (tpR K M') Y (r + r + 1) ((tpR K M').mul Y (tpR K M').one)))
    = sum (toSemi (tpR K M')) (fun k => pw (tpR K M') Y (tri (k + 1))) (rng (r + r + 2 + 1)) := by
  have h := shift_subst K r M' Y hY hr K.one K.one (by lib_ring)
  rw [iota_one] at h
  have e1 : sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (pw (tpR K M') (tpR K M').one k) (pw (tpR K M') Y (tri (k + 1)))) (rng (r + r + 2 + 1))
      = sum (toSemi (tpR K M')) (fun k => pw (tpR K M') Y (tri (k + 1))) (rng (r + r + 2 + 1)) :=
    sum_ext (toSemi (tpR K M')) _ _ (fun k => by rw [pw_one'']; lib_ring) _
  have e2 : sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (pw (tpR K M') (tpR K M').one (k + 1)) (pw (tpR K M') Y (tri (k + 1)))) (rng (r + r + 2 + 1))
      = sum (toSemi (tpR K M')) (fun k => pw (tpR K M') Y (tri (k + 1))) (rng (r + r + 2 + 1)) :=
    sum_ext (toSemi (tpR K M')) _ _ (fun k => by rw [pw_one'']; lib_ring) _
  rw [e1, e2] at h
  have hP1 : P (tpR K M') Y (r + r + 2) (tpR K M').one
      = (tpR K M').mul ((tpR K M').add (tpR K M').one (tpR K M').one) (P (tpR K M') Y (r + r + 1) ((tpR K M').mul Y (tpR K M').one)) := rfl
  rw [hP1] at h
  apply two_cancel K M' h2
  rw [← h]
  generalize qp (tpR K M') Y ((r + r + 2) + (r + r + 2)) = Q
  generalize P (tpR K M') Y (r + r + 2) ((tpR K M').mul Y (tpR K M').one) = A
  generalize P (tpR K M') Y (r + r + 1) ((tpR K M').mul Y (tpR K M').one) = B
  lib_ring

end LibPsiProd

#print axioms LibPsiProd.psi_subst

#print axioms LibPsiProd.pw_one''
