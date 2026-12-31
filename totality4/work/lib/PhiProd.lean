/-
  lib/PhiProd.lean — T46 shared library (G1101b): φ(Y)·(Y;Y)²·(Y⁴;Y⁴)² = (Y²;Y²)⁵, division-free.

  Y in R[X]/(X^{M'+1}) with Y^{2r₀+2} = 0, (K₀+1)² > 2r₀+1, T = K₀ + r₀:
    phi_prod   φ_{K₀}(Y) · (Y;Y)_{2T}² · (Y⁴;Y⁴)_T² = (Y²;Y²)_{2T}³ · (Y²;Y²)_T²        (φ_{K₀}(Y) = Σ_{|k|≤K₀} Y^{k²})
  (ThetaSubst.theta_subst at c = 1, EtaQuot.even_split at Y and Y², (1+a)(1−a) = 1−a².) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ProdId

namespace LibPhiProd
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch
  LibThetaSubst LibEtaQuot

variable {R : Type} (K : CRing R)

theorem odd_pm (Y : R) : ∀ T, K.mul (prodF K (fun n => K.add K.one (pw K Y (n + n + 1))) T) (oddP K Y T) = oddP K (pw K Y 2) T
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | T + 1 => by
    show K.mul (K.mul (prodF K (fun n => K.add K.one (pw K Y (n + n + 1))) T) (K.add K.one (pw K Y (T + T + 1))))
        (K.mul (oddP K Y T) (sub K K.one (pw K Y (T + T + 1))))
      = K.mul (oddP K (pw K Y 2) T) (sub K K.one (pw K (pw K Y 2) (T + T + 1)))
    rw [← odd_pm Y T, LibMacMahon.pw_pw, show 2 * (T + T + 1) = (T + T + 1) + (T + T + 1) by lib_nat, LibLucasDbl.pw_add' K Y (T + T + 1) (T + T + 1)]
    show _ = K.mul _ (K.add K.one (K.neg _))
    show K.mul (K.mul _ _) (K.mul _ (K.add K.one (K.neg _))) = _
    lib_ring

theorem pw_one3 {S : Type} (T : CRing S) : ∀ k, pw T T.one k = T.one
  | 0 => rfl
  | k + 1 => by show T.mul (pw T T.one k) T.one = T.one; rw [pw_one3 T k]; lib_ring

section Main
variable (r0 M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r0 + r0 + 1 + 1) = (tpR K M').zero)

include hY in
theorem phi_theta (K0 : Nat) (hK : r0 + r0 + 1 < (K0 + 1) * (K0 + 1)) :
    zs (tpR K M') (fun k => pw (tpR K M') Y (sqN k)) K0
      = (tpR K M').mul (qp (tpR K M') (pw (tpR K M') Y 2) ((K0 + r0) + (K0 + r0)))
          ((tpR K M').mul (prodF (tpR K M') (fun n => (tpR K M').add (tpR K M').one (pw (tpR K M') Y (n + n + 1))) (K0 + r0))
            (prodF (tpR K M') (fun n => (tpR K M').add (tpR K M').one (pw (tpR K M') Y (n + n + 1))) (K0 + r0))) := by
  have h := theta_subst K r0 M' Y hY K0 hK K.one (by lib_ring)
  rw [iota_one, show (tpR K M').mul Y Y = pw (tpR K M') Y 2 by show _ = (tpR K M').mul ((tpR K M').mul (tpR K M').one Y) Y; lib_ring,
    prodF_ext (tpR K M') _ (fun n => (tpR K M').mul ((tpR K M').add (tpR K M').one (pw (tpR K M') Y (n + n + 1))) ((tpR K M').add (tpR K M').one (pw (tpR K M') Y (n + n + 1))))
      (fun n => by lib_ring) _, prodF_mul] at h
  rw [h, zs_halves]
  refine congr (congrArg (tpR K M').add (sum_ext (toSemi (tpR K M')) _ _ (fun k => by
      rw [pw_one3]; show pw (tpR K M') Y (k * k) = (tpR K M').mul (tpR K M').one (pw (tpR K M') Y (k * k)); lib_ring) _))
    (sum_ext (toSemi (tpR K M')) _ _ (fun k => by
      rw [pw_one3]; show pw (tpR K M') Y ((k + 1) * (k + 1)) = (tpR K M').mul (tpR K M').one (pw (tpR K M') Y ((k + 1) * (k + 1))); lib_ring) _)

include hY in
/-- **φ(Y)·(Y;Y)²·(Y⁴;Y⁴)² = (Y²;Y²)⁵** (lengths 2T, T). -/
theorem phi_prod (K0 : Nat) (hK : r0 + r0 + 1 < (K0 + 1) * (K0 + 1)) :
    (tpR K M').mul (zs (tpR K M') (fun k => pw (tpR K M') Y (sqN k)) K0)
      ((tpR K M').mul ((tpR K M').mul (qp (tpR K M') Y ((K0 + r0) + (K0 + r0))) (qp (tpR K M') Y ((K0 + r0) + (K0 + r0))))
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') Y 2) 2) (K0 + r0)) (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') Y 2) 2) (K0 + r0))))
    = (tpR K M').mul
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') Y 2) ((K0 + r0) + (K0 + r0)))
          ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') Y 2) ((K0 + r0) + (K0 + r0))) (qp (tpR K M') (pw (tpR K M') Y 2) ((K0 + r0) + (K0 + r0)))))
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') Y 2) (K0 + r0)) (qp (tpR K M') (pw (tpR K M') Y 2) (K0 + r0))) := by
  rw [phi_theta K r0 M' Y hY K0 hK, even_split (tpR K M') Y (K0 + r0)]
  have e2 := even_split (tpR K M') (pw (tpR K M') Y 2) (K0 + r0)
  have hodd := odd_pm (tpR K M') Y (K0 + r0)
  generalize qp (tpR K M') (pw (tpR K M') Y 2) ((K0 + r0) + (K0 + r0)) = E22 at e2 ⊢
  generalize qp (tpR K M') (pw (tpR K M') Y 2) (K0 + r0) = E2T
  generalize prodF (tpR K M') (fun n => (tpR K M').add (tpR K M').one (pw (tpR K M') Y (n + n + 1))) (K0 + r0) = O at hodd ⊢
  generalize oddP (tpR K M') Y (K0 + r0) = Om at hodd ⊢
  generalize oddP (tpR K M') (pw (tpR K M') Y 2) (K0 + r0) = Om2 at hodd e2 ⊢
  generalize qp (tpR K M') (pw (tpR K M') (pw (tpR K M') Y 2) 2) (K0 + r0) = Q4 at e2 ⊢
  lib_lcz (tpR K M') [e2, hodd]
    [(tpR K M').neg ((tpR K M').mul E22 ((tpR K M').mul ((tpR K M').mul E2T E2T) ((tpR K M').add E22 ((tpR K M').mul Q4 Om2)))),
     (tpR K M').mul E22 ((tpR K M').mul ((tpR K M').mul E2T E2T) ((tpR K M').mul ((tpR K M').mul Q4 Q4) ((tpR K M').add ((tpR K M').mul O Om) Om2)))]

end Main

end LibPhiProd

#print axioms LibPhiProd.odd_pm
#print axioms LibPhiProd.phi_theta
#print axioms LibPhiProd.phi_prod

#print axioms LibPhiProd.pw_one3
