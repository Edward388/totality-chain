/-
  lib/Eta27Final.lean — T46 shared library (G1101e): agent1's 27a-eta, proved (truncated).

  In R[q]/(q^{M'+1}), M' ≥ 1, R without 2-torsion:
    eta27_full   q·(q³;q³)²·(q⁹;q⁹)² = Σ_{x≡1, y≡0 (3)} x·q^{x²−xy+y²}        (OPEN_LEMMAS 27a-eta, every coefficient up to q^{M'})
  Chain: Eta27Red.eta27_red (lattice side as eta products) + Cubic27Q.cubic_Y ((q⁹;q⁹)² = φ(q²⁷)ψ(q⁶) − q⁶φ(q³)ψ(q⁵⁴)) + Eta27Full.psiN/phiN,
  products normalized to length M', and cancellation of the unit (q⁶;q⁶)(q¹²;q¹²)². Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Eta27Full

namespace LibEta27Final
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibTPInv LibQuintCancel LibZSum LibQuintTerm
  LibEta27Full LibCubic27Q LibPhi27

variable {R : Type} (K : CRing R) (M' : Nat)

/-- (q⁹;q⁹)² = φ(q²⁷)ψ(q⁶) − q⁶φ(q³)ψ(q⁵⁴), normalized. -/
theorem cubN (hM : 1 ≤ M') :
    (tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 9) M') (qp (tpR K M') (pw (tpR K M') (X K M') 9) M')
    = (tpR K M').add
        ((tpR K M').mul (zs (tpR K M') (fun d => pw (tpR K M') (X K M') (27 * sqN d)) M')
          (sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (X K M') (6 * tri (i + 1))) (rng M')))
        ((tpR K M').neg ((tpR K M').mul (pw (tpR K M') (X K M') 6)
          ((tpR K M').mul (zs (tpR K M') (fun k => pw (tpR K M') (X K M') (3 * sqN k)) M')
            (sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (X K M') (54 * tri (i + 1))) (rng M'))))) := by
  have hY : pw (tpR K M') (pw (tpR K M') (X K M') 3) (M' + 1) = (tpR K M').zero := by
    rw [LibMacMahon.pw_pw]; exact X_pow_high K M' _ (by rw [show 3 * (M' + 1) = M' + (M' + M' + 3) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _))
  have h := cubic_Y K M' M' (pw (tpR K M') (X K M') 3) hY hM
  have big : ∀ a : Nat, M' ≤ (M' + M' + 1) * a + M' := fun a => Nat.le_add_left _ _
  rw [LibMacMahon.pw_pw (tpR K M') (X K M') 3 3, qpN K M' (3 * 3) (by decide) _ (by
      show M' ≤ M' + M' + 1 + (M' + M' + 1) + (M' + M' + 1)
      exact Nat.le_trans (Nat.le_add_right M' M') (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))] at h
  rw [show (3 * 3 : Nat) = 9 from rfl] at h
  rw [h]
  have hθ : zs (tpR K M') (fun d => pw (tpR K M') (pw (tpR K M') (X K M') 9) (3 * sqN d)) (M' + M' + 1)
      = zs (tpR K M') (fun d => pw (tpR K M') (X K M') (27 * sqN d)) M' := by
    rw [← zsN K M' _ (M' + M' + 1) (Nat.le_trans (Nat.le_add_right M' M') (Nat.le_succ _)) (supp_sq K M' 27 (by decide))]
    unfold zs
    exact sum_ext (toSemi (tpR K M')) _ _ (fun i => by
      show pw (tpR K M') (pw (tpR K M') (X K M') 9) (3 * sqN (Int.ofNat i - Int.ofNat (M' + M' + 1))) = pw (tpR K M') (X K M') (27 * sqN (Int.ofNat i - Int.ofNat (M' + M' + 1)))
      rw [LibMacMahon.pw_pw, show 9 * (3 * sqN (Int.ofNat i - Int.ofNat (M' + M' + 1))) = 27 * sqN (Int.ofNat i - Int.ofNat (M' + M' + 1)) by lib_nat]) _
  have hψ6 : sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 2) (tri (i + 1))) (rng (3 * (M' + M' + 1 + (M' + M' + 1) + 1)))
      = sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (X K M') (6 * tri (i + 1))) (rng M') := by
    rw [sum_ext (toSemi (tpR K M')) _ (fun i => pw (tpR K M') (X K M') (6 * tri (i + 1))) (fun i => by
      rw [LibMacMahon.pw_pw, LibMacMahon.pw_pw, show 3 * (2 * tri (i + 1)) = 6 * tri (i + 1) by lib_nat]) _]
    exact sumN K M' _ _ (by rw [show 3 * (M' + M' + 1 + (M' + M' + 1) + 1) = M' + (11 * M' + 9) by lib_nat]; exact Nat.le_add_right _ _)
      (fun j => by show pw (tpR K M') (X K M') (6 * tri (M' + j + 1)) = _; exact tri_tail K M' 6 (by decide) hM j)
  have hφ : zs (tpR K M') (fun k => pw (tpR K M') (pw (tpR K M') (X K M') 3) (sqN k)) (3 * (M' + M' + 1))
      = zs (tpR K M') (fun k => pw (tpR K M') (X K M') (3 * sqN k)) M' := by
    rw [← zsN K M' _ (3 * (M' + M' + 1)) (by rw [show 3 * (M' + M' + 1) = M' + (5 * M' + 3) by lib_nat]; exact Nat.le_add_right _ _) (supp_sq K M' 3 (by decide))]
    unfold zs
    exact sum_ext (toSemi (tpR K M')) _ _ (fun i => LibMacMahon.pw_pw (tpR K M') _ 3 _) _
  have hψ54 : S18 (tpR K M') (pw (tpR K M') (X K M') 3) (M' + M' + 1) = sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (X K M') (54 * tri (i + 1))) (rng M') := by
    unfold S18
    rw [sum_ext (toSemi (tpR K M')) _ (fun i => pw (tpR K M') (X K M') (54 * tri (i + 1))) (fun i => by
      rw [LibMacMahon.pw_pw, show 3 * (18 * tri (i + 1)) = 54 * tri (i + 1) by lib_nat]) _]
    exact sumN K M' _ _ (Nat.le_trans (Nat.le_add_right M' M') (Nat.le_succ _))
      (fun j => by show pw (tpR K M') (X K M') (54 * tri (M' + j + 1)) = _; exact tri_tail K M' 54 (by decide) hM j)
  rw [hθ, hψ6, hφ, hψ54, LibMacMahon.pw_pw (tpR K M') (X K M') 3 2]

open LibLat27Term LibLat27Split LibEta27Red in
/-- eta27_red, normalized. -/
theorem redN (hM : 1 ≤ M') (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) :
    (tpR K M').mul
      ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 12) M') (qp (tpR K M') (pw (tpR K M') (X K M') 12) M')))
      (zs (tpR K M') (fun s => zs (tpR K M') (fun w => L27 (tpR K M') (X K M') s w) (2 * (M' + 1))) (M' + 1))
    = (tpR K M').add
        ((tpR K M').mul ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 12) M') (qp (tpR K M') (pw (tpR K M') (X K M') 12) M'))
          ((tpR K M').mul ((tpR K M').mul (X K M')
            ((tpR K M').mul ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 3) M') (qp (tpR K M') (pw (tpR K M') (X K M') 3) M'))
              ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 12) M') (qp (tpR K M') (pw (tpR K M') (X K M') 12) M'))))
            (zs (tpR K M') (fun d => pw (tpR K M') (X K M') (27 * sqN d)) M')))
        ((tpR K M').neg ((tpR K M').mul (pw (tpR K M') (X K M') 7)
          ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')
            ((tpR K M').mul
              ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')
                ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')
                  ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')
                    ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M') (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')))))
              (sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (X K M') (54 * tri (i + 1))) (rng M')))))) := by
  have h := eta27_red K M' hM h2 M' (Nat.lt_succ_self M')
  rw [LibMacMahon.pw_pw (tpR K M') (X K M') 3 2, LibMacMahon.pw_pw (tpR K M') (X K M') 6 2, LibMacMahon.pw_pw (tpR K M') (X K M') 3 4,
    show (3 * 2 : Nat) = 6 from rfl, show (6 * 2 : Nat) = 12 from rfl,
    qpN K M' 6 (by decide) (M' + M' + 2 + M') (by rw [show M' + M' + 2 + M' = M' + (M' + 2 + M') by lib_nat]; exact Nat.le_add_right _ _),
    qpN K M' 3 (by decide) ((M' + M' + 2 + M') + (M' + M' + 2 + M')) (by rw [show (M' + M' + 2 + M') + (M' + M' + 2 + M') = M' + (5 * M' + 4) by lib_nat]; exact Nat.le_add_right _ _),
    qpN K M' 6 (by decide) (M' + M' + 1) (by rw [show M' + M' + 1 = M' + (M' + 1) by lib_nat]; exact Nat.le_add_right _ _)] at h
  have hθ : th27 (tpR K M') (X K M') (M' + 1) = zs (tpR K M') (fun d => pw (tpR K M') (X K M') (27 * sqN d)) M' :=
    zsN K M' _ (M' + 1) (Nat.le_succ _) (supp_sq K M' 27 (by decide))
  have hψ : psi27 (tpR K M') (X K M') (M' + 1) = sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (X K M') (54 * tri (i + 1))) (rng M') := by
    unfold psi27
    rw [sum_ext (toSemi (tpR K M')) _ (fun i => pw (tpR K M') (X K M') (54 * tri (i + 1))) (fun i => by
      rw [show 27 * prN (Int.ofNat i) = 54 * tri (i + 1) by
        have := e_prN i; rw [show 27 * prN (Int.ofNat i) = 3 * (9 * prN (Int.ofNat i)) by lib_nat, this]; lib_nat]) _]
    exact sumN K M' _ _ (Nat.le_succ _) (fun j => by show pw (tpR K M') (X K M') (54 * tri (M' + j + 1)) = _; exact tri_tail K M' 54 (by decide) hM j)
  rw [hθ, hψ] at h
  exact h

open LibLat27Term in
/-- **agent1 OPEN 27a-eta (truncated): q(q³;q³)²(q⁹;q⁹)² = Σ_{x≡1, y≡0 (3)} x q^{x²−xy+y²}** in R[q]/(q^{M'+1}), M' ≥ 1,
    R without 2-torsion. The lattice sum is Σ_{|s|≤M'+1} Σ_{|w|≤2(M'+1)} (3s+1) q^{(3s+1)² − 3(3s+1)w + 9w²} (x = 3s+1, y = 3w). -/
theorem eta27_full (hM : 1 ≤ M') (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) :
    (tpR K M').mul (X K M')
      ((tpR K M').mul ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 3) M') (qp (tpR K M') (pw (tpR K M') (X K M') 3) M'))
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 9) M') (qp (tpR K M') (pw (tpR K M') (X K M') 9) M')))
    = zs (tpR K M') (fun s => zs (tpR K M') (fun w => L27 (tpR K M') (X K M') s w) (2 * (M' + 1))) (M' + 1) := by
  let u := (tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')
    ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 12) M') (qp (tpR K M') (pw (tpR K M') (X K M') 12) M'))
  have hu0 : coeff K M' u 0 = K.one := by
    show coeff K M' ((tpR K M').mul _ ((tpR K M').mul _ _)) 0 = K.one
    rw [coeff0_mul, coeff0_mul, coeff0_qpc K M' 6 (by decide), coeff0_qpc K M' 12 (by decide)]; lib_ring
  have huv := mul_tinv K M' u hu0
  apply cancel_unit (tpR K M') u (tinv K M' u) _ _ huv
  have hr := redN K M' hM h2
  have hc := cubN K M' hM
  have hpsi := psiN K M' hM h2
  have hphi := phiN K M' hM
  show (tpR K M').mul ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')
    ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 12) M') (qp (tpR K M') (pw (tpR K M') (X K M') 12) M'))) _ = _
  rw [hr, show pw (tpR K M') (X K M') 7 = (tpR K M').mul (pw (tpR K M') (X K M') 6) (X K M') from rfl]
  generalize qp (tpR K M') (pw (tpR K M') (X K M') 3) M' = Q3 at hc hpsi hphi ⊢
  generalize qp (tpR K M') (pw (tpR K M') (X K M') 6) M' = Q6 at hc hpsi hphi ⊢
  generalize qp (tpR K M') (pw (tpR K M') (X K M') 9) M' = Q9 at hc hpsi hphi ⊢
  generalize qp (tpR K M') (pw (tpR K M') (X K M') 12) M' = Q12 at hc hpsi hphi ⊢
  generalize zs (tpR K M') (fun d => pw (tpR K M') (X K M') (27 * sqN d)) M' = th at hc ⊢
  generalize sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (X K M') (6 * tri (i + 1))) (rng M') = p6 at hc hpsi ⊢
  generalize zs (tpR K M') (fun k => pw (tpR K M') (X K M') (3 * sqN k)) M' = f3 at hc hphi ⊢
  generalize sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (X K M') (54 * tri (i + 1))) (rng M') = p54 at hc ⊢
  generalize pw (tpR K M') (X K M') 6 = q6 at hc ⊢
  generalize X K M' = q at hc ⊢
  lib_lcz (tpR K M') [hc, hpsi, hphi]
    [(tpR K M').mul ((tpR K M').mul Q6 ((tpR K M').mul Q12 Q12)) ((tpR K M').mul q ((tpR K M').mul Q3 Q3)),
     (tpR K M').mul ((tpR K M').mul Q12 Q12) ((tpR K M').mul q ((tpR K M').mul ((tpR K M').mul Q3 Q3) th)),
     (tpR K M').neg ((tpR K M').mul q6 ((tpR K M').mul q ((tpR K M').mul Q6 p54)))]

end LibEta27Final

#print axioms LibEta27Final.cubN
#print axioms LibEta27Final.redN
#print axioms LibEta27Final.eta27_full
