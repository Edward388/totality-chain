/-
  lib/Eta27Full.lean — T46 shared library (G1101d): normalization lemmas for the full 27a-eta assembly.

  In R[q]/(q^{M'+1}):
    qpN       (q^c; q^c)_len = (q^c; q^c)_{M'}  for len ≥ M', c ≥ 1
    coeff0_qpc   (q^c;q^c)_m has constant term 1 (c ≥ 1) — a unit (TPInv)
    cancel_unit  u·a = u·b, u·v = 1 ⇒ a = b
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Cubic27Q
import lib.PhiProd
import lib.Eta27Red

namespace LibEta27Full
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibTPInv LibQuintCancel

variable {R : Type} (K : CRing R) (M' : Nat)

theorem qpN (c : Nat) (hc : 1 ≤ c) (len : Nat) (hlen : M' ≤ len) :
    qp (tpR K M') (pw (tpR K M') (X K M') c) len = qp (tpR K M') (pw (tpR K M') (X K M') c) M' := by
  obtain ⟨t, ht⟩ := LibMacMahon.exists_add hlen
  rw [ht]
  exact LibJTPSum.qp_tail (tpR K M') _ M' (fun n hn => by
    rw [LibMacMahon.pw_pw]; exact X_pow_high K M' _ (Nat.lt_of_lt_of_le hn (Nat.le_mul_of_pos_left n hc))) t

theorem coeff0_qpc (c : Nat) (hc : 1 ≤ c) : ∀ m, coeff K M' (qp (tpR K M') (pw (tpR K M') (X K M') c) m) 0 = K.one
  | 0 => coeff0_one K M'
  | m + 1 => by
    show coeff K M' ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') c) m)
      ((tpR K M').add (tpR K M').one ((tpR K M').neg (pw (tpR K M') (pw (tpR K M') (X K M') c) (m + 1))))) 0 = K.one
    rw [coeff0_mul, coeff0_qpc c hc m, coeff_add K M' _ _ 0 (Nat.zero_le M'), coeff0_one, LibMacMahon.pw_pw]
    have hneg : coeff K M' ((tpR K M').neg (pw (tpR K M') (X K M') (c * (m + 1)))) 0 = K.neg (coeff K M' (pw (tpR K M') (X K M') (c * (m + 1))) 0) := by
      have e : (tpR K M').neg (pw (tpR K M') (X K M') (c * (m + 1))) = (tpR K M').mul (iota K M' (K.neg K.one)) (pw (tpR K M') (X K M') (c * (m + 1))) := by
        rw [iota_neg, iota_one]; lib_ring
      rw [e, coeff_iota_mul K M' _ _ 0 (Nat.zero_le M')]; lib_ring
    rw [hneg, coeff_X_pow K M' _ 0 (Nat.zero_le M')]
    obtain ⟨c', hc'⟩ := LibMacMahon.exists_add hc
    rw [hc']
    show K.mul K.one (K.add K.one (K.neg (LibLegSum.indK (toSemi K) (decide (0 = (1 + c') * (m + 1)))))) = K.one
    rw [show decide (0 = (1 + c') * (m + 1)) = false by
      rw [show (1 + c') * (m + 1) = ((1 + c') * m + c') + 1 by lib_nat]; rfl]
    show K.mul K.one (K.add K.one (K.neg K.zero)) = K.one
    lib_ring

theorem cancel_unit {S : Type} (T : CRing S) (u v a b : S) (huv : T.mul u v = T.one) (h : T.mul u a = T.mul u b) : a = b := by
  calc a = T.mul (T.mul u v) a := by rw [huv]; lib_ring
    _ = T.mul v (T.mul u a) := by lib_ring
    _ = T.mul v (T.mul u b) := by rw [h]
    _ = T.mul (T.mul u v) b := by lib_ring
    _ = b := by rw [huv]; lib_ring

open LibZSum LibQuintTerm in
theorem zsN (f : Int → TP R M') (W : Nat) (hW : M' ≤ W) (hS : Supp (tpR K M') f M') : zs (tpR K M') f W = zs (tpR K M') f M' := by
  obtain ⟨e, he⟩ := LibMacMahon.exists_add hW
  rw [he]; exact zs_extend (tpR K M') f M' e hS

theorem sumN (g : Nat → TP R M') (W : Nat) (hW : M' ≤ W) (hz : ∀ j, g (M' + j) = (tpR K M').zero) :
    sum (toSemi (tpR K M')) g (rng W) = sum (toSemi (tpR K M')) g (rng M') := by
  obtain ⟨e, he⟩ := LibMacMahon.exists_add hW
  rw [he]; exact LibQuintProd.sum_tail_zero (tpR K M') g M' e (fun j _ => hz j)

open LibZSum LibQuintTerm in
/-- the support of q^{c·k²} (c ≥ 1) in the window M' -/
theorem supp_sq (c : Nat) (hc : 1 ≤ c) : Supp (tpR K M') (fun k => pw (tpR K M') (X K M') (c * sqN k)) M' := fun i =>
  have big : M' < c * ((M' + 1 + i) * (M' + 1 + i)) :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self M') (Nat.le_trans (Nat.le_add_right _ i) (LibQuintRegroup.le_sq' _)))
      (Nat.le_mul_of_pos_left _ hc)
  ⟨X_pow_high K M' _ big, by
    show pw (tpR K M') (X K M') (c * sqN (- Int.ofNat (M' + 1 + i))) = (tpR K M').zero
    rw [LibQuintSplit.sqN_negOfNat]; exact X_pow_high K M' _ big⟩

theorem tri_tail (c : Nat) (hc : 2 ≤ c) (hM : 1 ≤ M') (j : Nat) : pw (tpR K M') (X K M') (c * tri (M' + j + 1)) = (tpR K M').zero := by
  apply X_pow_high K M'
  have h1 : M' ≤ tri (M' + j + 1) := Nat.le_trans (Nat.le_add_right M' j) (Nat.le_of_succ_le_succ (LibJacobiDiag.tri_ge (M' + j + 1)))
  have h2 : 2 * tri (M' + j + 1) ≤ c * tri (M' + j + 1) := Nat.mul_le_mul_right _ hc
  have h3 : M' + 1 ≤ 2 * tri (M' + j + 1) := by
    rw [show 2 * tri (M' + j + 1) = tri (M' + j + 1) + tri (M' + j + 1) by lib_nat]
    exact Nat.add_le_add h1 (Nat.le_trans hM h1)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self M') (Nat.le_trans h3 h2)

section Final
open LibZSum LibQuintTerm LibProdId LibPhiProd

/-- ψ(q⁶)·(q⁶;q⁶) = (q¹²;q¹²)², normalized. -/
theorem psiN (hM : 1 ≤ M') (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) :
    (tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M') (sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (X K M') (6 * tri (i + 1))) (rng M'))
      = (tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 12) M') (qp (tpR K M') (pw (tpR K M') (X K M') 12) M') := by
  have hY : pw (tpR K M') (pw (tpR K M') (X K M') 6) (M' + 1) = (tpR K M').zero := by
    rw [LibMacMahon.pw_pw]; exact X_pow_high K M' _ (by rw [show 6 * (M' + 1) = M' + (5 * M' + 6) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _))
  have h := psi_prod K M' M' (pw (tpR K M') (X K M') 6) hY hM h2
  rw [LibMacMahon.pw_pw (tpR K M') (X K M') 6 2] at h
  rw [← h]
  refine congrArg _ ?_
  rw [sum_ext (toSemi (tpR K M')) (fun k => pw (tpR K M') (pw (tpR K M') (X K M') 6) (tri (k + 1))) (fun k => pw (tpR K M') (X K M') (6 * tri (k + 1)))
    (fun k => LibMacMahon.pw_pw (tpR K M') _ 6 _) _]
  exact (sumN K M' _ _ (by rw [show M' + M' + 2 + 1 = M' + (M' + 3) by lib_nat]; exact Nat.le_add_right _ _)
    (fun j => by show pw (tpR K M') (X K M') (6 * tri (M' + j + 1)) = _; exact tri_tail K M' 6 (by decide) hM j)).symm

/-- φ(q³)·(q³;q³)²·(q¹²;q¹²)² = (q⁶;q⁶)⁵, normalized. -/
theorem phiN (hM : 1 ≤ M') :
    (tpR K M').mul (zs (tpR K M') (fun k => pw (tpR K M') (X K M') (3 * sqN k)) M')
      ((tpR K M').mul ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 3) M') (qp (tpR K M') (pw (tpR K M') (X K M') 3) M'))
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 12) M') (qp (tpR K M') (pw (tpR K M') (X K M') 12) M')))
    = (tpR K M').mul
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')
          ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M') (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')))
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) M') (qp (tpR K M') (pw (tpR K M') (X K M') 6) M')) := by
  have hY : pw (tpR K M') (pw (tpR K M') (X K M') 3) (M' + M' + 1 + 1) = (tpR K M').zero := by
    rw [LibMacMahon.pw_pw]; exact X_pow_high K M' _ (by rw [show 3 * (M' + M' + 1 + 1) = M' + (5 * M' + 6) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _))
  have hK : M' + M' + 1 < (M' + 1) * (M' + 1) := by
    rw [show (M' + 1) * (M' + 1) = (M' + M' + 1) + M' * M' by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hM hM)
  have h := phi_prod K M' M' (pw (tpR K M') (X K M') 3) hY M' hK
  rw [LibMacMahon.pw_pw (tpR K M') (X K M') 3 2, LibMacMahon.pw_pw (tpR K M') (X K M') (3 * 2) 2,
    qpN K M' 3 (by decide) (M' + M' + (M' + M')) (Nat.le_trans (Nat.le_add_right M' M') (Nat.le_add_right _ _)),
    qpN K M' (3 * 2) (by decide) (M' + M' + (M' + M')) (Nat.le_trans (Nat.le_add_right M' M') (Nat.le_add_right _ _)),
    qpN K M' (3 * 2) (by decide) (M' + M') (Nat.le_add_right M' M'),
    qpN K M' (3 * 2 * 2) (by decide) (M' + M') (Nat.le_add_right M' M')] at h
  have hz : zs (tpR K M') (fun k => pw (tpR K M') (pw (tpR K M') (X K M') 3) (sqN k)) M' = zs (tpR K M') (fun k => pw (tpR K M') (X K M') (3 * sqN k)) M' := by
    unfold zs; exact sum_ext (toSemi (tpR K M')) _ _ (fun i => LibMacMahon.pw_pw (tpR K M') _ 3 _) _
  rw [hz] at h
  exact h

end Final

end LibEta27Full

#print axioms LibEta27Full.qpN
#print axioms LibEta27Full.coeff0_qpc
#print axioms LibEta27Full.cancel_unit
#print axioms LibEta27Full.zsN
#print axioms LibEta27Full.supp_sq
#print axioms LibEta27Full.tri_tail
#print axioms LibEta27Full.psiN
#print axioms LibEta27Full.phiN

#print axioms LibEta27Full.sumN
