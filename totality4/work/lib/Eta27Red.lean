/-
  lib/Eta27Red.lean — T46 shared library (G1096a): pieces of the reduction of 27a-eta to an eta-product identity.

    od27_eq    3s(3s−1) = 6·(s(3s−1)/2)
    s6m_refl   Σ_{|s|≤W}(6s−1)q^{3s(3s−1)} = −Σ_{|t|≤W}(6t+1)(q⁶)^{t(3t+1)/2}          (exact, any window)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Cl6Q
import lib.Lat27Odd
import lib.PsiProd

namespace LibEta27Red
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibQuintTerm LibCl6Term LibCl6Core LibLat27Term LibLat27Split LibCastZ LibTPoly LibTPChar LibQPoch

theorem od27_eq (s : Int) : od27 s = 6 * C0 s := by
  apply nat_eq
  show Int.ofNat (od27 s) = 6 * Int.ofNat (C0 s)
  rw [c_od27, show (6 : Int) * Int.ofNat (C0 s) = 3 * (2 * Int.ofNat (C0 s)) by lib_int, c2_C0]; lib_int

section Gen
variable {R : Type} (K : CRing R) (q : R)

theorem s6m_refl (W : Nat) :
    zs K (fun s => K.mul (castZ K (6 * s - 1)) (pw K q (od27 s))) W = K.neg (S6 K (pw K q 6) W) := by
  unfold S6
  rw [← zs_neg K (fun t => K.mul (castZ K (6 * t + 1)) (pw K (pw K q 6) (C1 t))) W]
  unfold zs
  rw [← sum_neg K]
  exact sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (castZ K (6 * (Int.ofNat i - Int.ofNat W) - 1)) (pw K q (od27 (Int.ofNat i - Int.ofNat W)))
      = K.neg (K.mul (castZ K (6 * -(Int.ofNat i - Int.ofNat W) + 1)) (pw K (pw K q 6) (C1 (-(Int.ofNat i - Int.ofNat W)))))
    rw [show 6 * -(Int.ofNat i - Int.ofNat W) + 1 = -(6 * (Int.ofNat i - Int.ofNat W) - 1) by lib_int, castZ_neg,
      show C1 (-(Int.ofNat i - Int.ofNat W)) = C0 (Int.ofNat i - Int.ofNat W) by
        rw [← C0_neg, show -(-(Int.ofNat i - Int.ofNat W)) = Int.ofNat i - Int.ofNat W by lib_int],
      LibMacMahon.pw_pw, od27_eq]
    lib_ring) _

theorem sqN_big_pos (r n i : Nat) (hn : r < n) : r < sqN (3 * Int.ofNat (n + 1 + i) + 1) := by
  show r < (3 * (n + 1 + i) + 1) * (3 * (n + 1 + i) + 1)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (by
    rw [show 3 * (n + 1 + i) + 1 = n + (2 * n + 3 * i + 4) by lib_nat]; exact Nat.le_add_right _ _)) (LibQuintRegroup.le_sq' _)

theorem sqN_big_neg (r n i : Nat) (hn : r < n) : r < sqN (3 * - Int.ofNat (n + 1 + i) + 1) := by
  rw [show 3 * - Int.ofNat (n + 1 + i) + 1 = - Int.ofNat (3 * (n + i) + 2) by
    show 3 * -(Int.ofNat n + 1 + Int.ofNat i) + 1 = -(3 * (Int.ofNat n + Int.ofNat i) + 2); lib_int, LibQuintSplit.sqN_negOfNat]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (by
    rw [show 3 * (n + i) + 2 = n + (2 * n + 3 * i + 2) by lib_nat]; exact Nat.le_add_right _ _)) (LibQuintRegroup.le_sq' _)

theorem A1_ext (r : Nat) (hP : ∀ e, r < e → pw K q e = K.zero) (W : Nat) (hW : r < W) :
    zs K (fun s => K.mul (castZ K (3 * s + 1)) (pw K q (sqN (3 * s + 1)))) (W + 1)
      = zs K (fun s => K.mul (castZ K (3 * s + 1)) (pw K q (sqN (3 * s + 1)))) W :=
  zs_extend K _ W 1 (fun i => ⟨by
      show K.mul _ (pw K q (sqN (3 * Int.ofNat (W + 1 + i) + 1))) = K.zero
      rw [hP _ (sqN_big_pos r W i hW)]; lib_ring,
    by
      show K.mul _ (pw K q (sqN (3 * - Int.ofNat (W + 1 + i) + 1))) = K.zero
      rw [hP _ (sqN_big_neg r W i hW)]; lib_ring⟩)

end Gen

section Red
variable {R : Type} (K : CRing R)

open LibEtaQuotQ LibCl6Q LibLat27Odd in
/-- **Reduction of 27a-eta to an eta-product identity** (truncated, no 2-torsion, r₀ ≥ 1, M' ≤ r₀):
    (q⁶;q⁶)·(q¹²;q¹²)²·L = (q¹²;q¹²)²·q(q³;q³)²(q¹²;q¹²)²·θ(q²⁷) − q⁷·(q⁶;q⁶)·(q⁶;q⁶)⁵·ψ(q⁵⁴),
    L = Σ_{x≡1, y≡0 (3)} x q^{x²−xy+y²}. So 27a-eta ⇔ the same identity with L replaced by q(q³;q³)²(q⁹;q⁹)². -/
theorem eta27_red (r0 : Nat) (h1 : 1 ≤ r0) (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) (M' : Nat) (hM : M' < r0 + 1) :
    (tpR K M').mul
      ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 2) (r0 + r0 + 2 + r0))
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 6) 2) r0) (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 6) 2) r0)))
      (zs (tpR K M') (fun s => zs (tpR K M') (fun w => L27 (tpR K M') (X K M') s w) (2 * (r0 + 1))) (r0 + 1))
    = (tpR K M').add
        ((tpR K M').mul ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 6) 2) r0) (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 6) 2) r0))
          ((tpR K M').mul ((tpR K M').mul (X K M')
            ((tpR K M').mul
              ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 3) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0)))
                (qp (tpR K M') (pw (tpR K M') (X K M') 3) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0))))
              ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 4) r0) (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 4) r0))))
            (th27 (tpR K M') (X K M') (r0 + 1))))
        ((tpR K M').neg ((tpR K M').mul (pw (tpR K M') (X K M') 7)
          ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 2) (r0 + r0 + 2 + r0))
            ((tpR K M').mul
              ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) (r0 + r0 + 1))
                ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) (r0 + r0 + 1))
                  ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) (r0 + r0 + 1))
                    ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 6) (r0 + r0 + 1)) (qp (tpR K M') (pw (tpR K M') (X K M') 6) (r0 + r0 + 1))))))
              (psi27 (tpR K M') (X K M') (r0 + 1)))))) := by
  have hP : ∀ e, M' < e → pw (tpR K M') (X K M') e = (tpR K M').zero := fun e he => X_pow_high K M' e he
  have hL := lat27 (tpR K M') (X K M') M' hP (r0 + 1) hM
  have hA : A1w (tpR K M') (X K M') (r0 + 1) = LibEtaQuotQ.A1 K M' (r0 + r0 + 2 + 1) := by
    unfold A1w LibEtaQuotQ.A1
    rw [show r0 + 1 + (r0 + 1) = r0 + r0 + 2 by lib_nat]
    exact (A1_ext (tpR K M') (X K M') M' hP (r0 + r0 + 2) (Nat.lt_of_lt_of_le hM (by
      rw [show r0 + r0 + 2 = (r0 + 1) + (r0 + 1) by lib_nat]; exact Nat.le_add_right _ _))).symm
  have hS : S6m (tpR K M') (X K M') (r0 + 1) = (tpR K M').neg (S6 (tpR K M') (pw (tpR K M') (X K M') 6) (r0 + r0 + 2)) := by
    unfold S6m
    rw [show r0 + 1 + (r0 + 1) = r0 + r0 + 2 by lib_nat]
    exact s6m_refl (tpR K M') (X K M') (r0 + r0 + 2)
  have hM3 : M' < 3 * (r0 + r0 + 1 + 1) := Nat.lt_of_lt_of_le hM (by
    rw [show 3 * (r0 + r0 + 1 + 1) = (r0 + 1) + (5 * r0 + 5) by lib_nat]; exact Nat.le_add_right _ _)
  have hE := eta27_q K r0 h1 h2 M' hM3
  have hY : pw (tpR K M') (pw (tpR K M') (X K M') 6) (r0 + r0 + 1 + 1) = (tpR K M').zero := by
    rw [LibMacMahon.pw_pw]; apply X_pow_high K M'
    exact Nat.lt_of_lt_of_le hM (by rw [show 6 * (r0 + r0 + 1 + 1) = (r0 + 1) + (11 * r0 + 11) by lib_nat]; exact Nat.le_add_right _ _)
  have hC := cl6_Y K r0 h1 M' (pw (tpR K M') (X K M') 6) hY
  rw [hL, hA, hS]
  generalize LibEtaQuotQ.A1 K M' (r0 + r0 + 2 + 1) = A at hE ⊢
  generalize S6 (tpR K M') (pw (tpR K M') (X K M') 6) (r0 + r0 + 2) = S6v at hC ⊢
  generalize th27 (tpR K M') (X K M') (r0 + 1) = th
  generalize psi27 (tpR K M') (X K M') (r0 + 1) = ps
  generalize qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 2) (r0 + r0 + 2 + r0) = E6 at hE ⊢
  generalize qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 6) 2) r0 = E12 at hC ⊢
  generalize qp (tpR K M') (pw (tpR K M') (X K M') 6) (r0 + r0 + 1) = Q6 at hC ⊢
  generalize (tpR K M').mul (X K M') ((tpR K M').mul
    ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 3) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0))) (qp (tpR K M') (pw (tpR K M') (X K M') 3) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0))))
    ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 4) r0) (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 4) r0))) = Lq at hE ⊢
  generalize pw (tpR K M') (X K M') 7 = q7
  lib_lcz (tpR K M') [hE, hC] [(tpR K M').neg ((tpR K M').mul ((tpR K M').mul E12 E12) th), (tpR K M').mul q7 ((tpR K M').mul E6 ps)]

end Red

end LibEta27Red

#print axioms LibEta27Red.s6m_refl
#print axioms LibEta27Red.A1_ext
#print axioms LibEta27Red.eta27_red

#print axioms LibEta27Red.od27_eq
#print axioms LibEta27Red.sqN_big_pos
#print axioms LibEta27Red.sqN_big_neg
