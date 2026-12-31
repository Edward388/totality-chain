/-
  lib/QuintProd.lean — T46 shared library (G1087o): the 27a-eta identity in product form, truncated.

  In R[X]/(X^{2r₀+2}) (r₀ ≥ 1), Y = X⁴, n = 2r₀ + 2, N' = 2r₀ + 1:
    eta27   (X²;X²)_{2(n+r₀)}·Π_{k<n+r₀}(1 − X^{2k+1})² · ((Y;Y)_{r₀}³ + (Y;Y)_{r₀}³)
              = (Y;Y)_{3N'} · (W + W),        W = Σ_{|t|≤n+1} (3t+1) X^{t(3t+2)}
  i.e. 2·φ(−X)·(X⁴;X⁴)³ = 2·(X⁴;X⁴)·Σ_t (3t+1)X^{3t²+2t} — agent1 OPEN 27a-eta after X = q³ (times q): Σ_{x≡1 (3)} x q^{x²} = q·φ(−q³)(q¹²;q¹²)².
  Chain: QuintCore.quint_core + JTPThetaTP.theta_c (c = −1) + JacobiSubst.jacobi_subst + PentSubst.pent_subst (Y = X⁴).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuintCore
import lib.JacobiSubst

namespace LibQuintProd
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibQuintZ LibQuintW LibQuintCore
  LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibJTPThetaTP LibPentSubst LibJacobiSubst

theorem tri_dbl : ∀ k, tri (k + 1) + tri (k + 1) = k * (k + 1)
  | 0 => rfl
  | k + 1 => by
    show (tri (k + 1) + (k + 1)) + (tri (k + 1) + (k + 1)) = (k + 1) * (k + 1 + 1)
    have h := tri_dbl k
    rw [show (tri (k + 1) + (k + 1)) + (tri (k + 1) + (k + 1)) = (tri (k + 1) + tri (k + 1)) + (k + 1) + (k + 1) by lib_nat, h]
    lib_nat

theorem tri_dbl0 (k : Nat) : tri k + tri k + k = k * k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [tri_dbl k]; lib_nat

theorem e_jac (k : Nat) : 4 * tri (k + 1) = 2 * prN (Int.ofNat k) := by
  show 4 * tri (k + 1) = 2 * (k * (k + 1))
  rw [← tri_dbl k]; lib_nat

theorem e_pent_pos (k : Nat) : 4 * (tri k + tri k + tri k + (k + k)) = B0 (Int.ofNat k) := by
  show _ = 2 * k * (3 * k + 1)
  rw [show 2 * k * (3 * k + 1) = 6 * (k * k) + 2 * k by lib_nat, ← tri_dbl0 k]; lib_nat

theorem e_pent_neg (k : Nat) : 4 * (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1)) = B0 (- Int.ofNat (k + 1)) := by
  show _ = 2 * (k + 1) * (3 * k + 2)
  rw [show 2 * (k + 1) * (3 * k + 2) = 6 * (k * (k + 1)) + 4 * (k + 1) by lib_nat, ← tri_dbl k]; lib_nat

section Prod
variable {R : Type} (K : CRing R) (r0 : Nat)

theorem X4_nil : pw (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) (r0 + 1) = (tpR K (r0 + r0 + 1)).zero := by
  rw [LibMacMahon.pw_pw]
  exact X_pow_high K _ _ (by
    show r0 + r0 + 1 < 4 * (r0 + 1)
    rw [show 4 * (r0 + 1) = (r0 + r0 + 1) + (r0 + r0 + 3) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _))

theorem thA_prod :
    thA (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 2)
      = (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0)))
          (prodF (tpR K (r0 + r0 + 1)) (fun k => (tpR K (r0 + r0 + 1)).mul
            ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k + k + 1)) ((tpR K (r0 + r0 + 1)).neg (tpR K (r0 + r0 + 1)).one)))
            ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k + k + 1)) ((tpR K (r0 + r0 + 1)).neg (tpR K (r0 + r0 + 1)).one))))
            (r0 + r0 + 2 + r0)) := by
  have hK : r0 + r0 + 1 < (r0 + r0 + 2 + 1) * (r0 + r0 + 2 + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hc : (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).neg (tpR K (r0 + r0 + 1)).one) ((tpR K (r0 + r0 + 1)).neg (tpR K (r0 + r0 + 1)).one)
      = (tpR K (r0 + r0 + 1)).one := by lib_ring
  unfold thA
  rw [zs_halves]
  exact (theta_c K r0 (r0 + r0 + 2) hK _ hc).symm

theorem Bj_jac (h1 : 1 ≤ r0) :
    Bj (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 2)
      = (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0)
          ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0)
            (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0)) := by
  let T := tpR K (r0 + r0 + 1)
  let Xx := X K (r0 + r0 + 1)
  rw [jacobi_subst K r0 (r0 + r0 + 1) (pw T Xx 4) (X4_nil K r0) h1, sum_rng_succ (toSemi T) _ (r0 + r0 + 2)]
  have hlast : pw T (pw T Xx 4) (tri (r0 + r0 + 2 + 1)) = T.zero := by
    rw [LibMacMahon.pw_pw]
    apply X_pow_high K
    rw [e_jac]
    show r0 + r0 + 1 < 2 * ((r0 + r0 + 2) * (r0 + r0 + 2 + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)))
  rw [hlast]
  unfold Bj
  refine Eq.trans ?_ (show sum (toSemi T) _ (rng (r0 + r0 + 2)) = T.add _ (T.mul _ (T.mul _ T.zero)) by
    rw [show ∀ a b c : TP R (r0 + r0 + 1), T.add a (T.mul b (T.mul c T.zero)) = a from fun a b c => by lib_ring])
  exact sum_ext (toSemi T) _ _ (fun k => by rw [LibMacMahon.pw_pw, e_jac]) _

theorem sum_tail_zero {S : Type} (T : CRing S) (f : Nat → S) (a b : Nat) (h : ∀ j, j < b → f (a + j) = T.zero) :
    sum (toSemi T) f (rng (a + b)) = sum (toSemi T) f (rng a) := by
  rw [sum_rng_add (toSemi T) f a b, LibZSum.sum_zero_of T _ b h]
  show T.add _ T.zero = _
  lib_ring

theorem Z0_pent (h1 : 1 ≤ r0) :
    Z (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) B0 ((r0 + r0 + 2) + (r0 + r0 + 2))
      = qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) ((r0 + r0 + 1) + (r0 + r0 + 1) + (r0 + r0 + 1)) := by
  let T := tpR K (r0 + r0 + 1)
  let Xx := X K (r0 + r0 + 1)
  rw [pent_subst K r0 (r0 + r0 + 1) (pw T Xx 4) (X4_nil K r0) h1]
  unfold Z
  rw [zs_halves]
  have hp : sum (toSemi T) (fun i => T.mul (sg T (Int.ofNat i)) (pw T Xx (B0 (Int.ofNat i)))) (rng ((r0 + r0 + 2) + (r0 + r0 + 2) + 1))
      = sum (toSemi T) (fun i => T.mul (sg T (Int.ofNat i)) (pw T Xx (B0 (Int.ofNat i)))) (rng (r0 + r0 + 1 + 1)) := by
    rw [show (r0 + r0 + 2) + (r0 + r0 + 2) + 1 = (r0 + r0 + 1 + 1) + (r0 + r0 + 3) by lib_nat]
    apply sum_tail_zero T
    intro j _
    show T.mul _ (pw T Xx (2 * (r0 + r0 + 1 + 1 + j) * (3 * (r0 + r0 + 1 + 1 + j) + 1))) = T.zero
    rw [X_pow_high K _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (r0 + r0 + 1)) (Nat.le_add_right _ j))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))]
    lib_ring
  have hn : sum (toSemi T) (fun i => T.mul (sg T (- Int.ofNat (i + 1))) (pw T Xx (B0 (- Int.ofNat (i + 1))))) (rng ((r0 + r0 + 2) + (r0 + r0 + 2)))
      = sum (toSemi T) (fun i => T.mul (sg T (- Int.ofNat (i + 1))) (pw T Xx (B0 (- Int.ofNat (i + 1))))) (rng (r0 + r0 + 1 + 1)) := by
    rw [show (r0 + r0 + 2) + (r0 + r0 + 2) = (r0 + r0 + 1 + 1) + (r0 + r0 + 2) by lib_nat]
    apply sum_tail_zero T
    intro j _
    rw [show - Int.ofNat (r0 + r0 + 1 + 1 + j + 1) = Int.negSucc (r0 + r0 + 1 + 1 + j) from rfl]
    show T.mul _ (pw T Xx (2 * (r0 + r0 + 1 + 1 + j + 1) * (3 * (r0 + r0 + 1 + 1 + j) + 2))) = T.zero
    rw [X_pow_high K _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (r0 + r0 + 1)) (Nat.le_trans (Nat.le_add_right _ j) (Nat.le_succ _)))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))]
    lib_ring
  rw [hp, hn]
  exact congr (congrArg T.add (sum_ext (toSemi T) _ _ (fun k => by
      show T.mul (pw T (T.neg T.one) k) (pw T Xx (B0 (Int.ofNat k))) = T.mul (pw T (T.neg T.one) k) (pw T (pw T Xx 4) (tri k + tri k + tri k + (k + k)))
      rw [LibMacMahon.pw_pw, e_pent_pos]) _))
    (sum_ext (toSemi T) _ _ (fun k => by
      show T.mul (pw T (T.neg T.one) (k + 1)) (pw T Xx (B0 (- Int.ofNat (k + 1))))
        = T.mul (pw T (T.neg T.one) (k + 1)) (pw T (pw T Xx 4) (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1)))
      rw [LibMacMahon.pw_pw, e_pent_neg]) _)

/-- **27a-eta, truncated product form.** 2·φ(−X)·(X⁴;X⁴)³ = 2·(X⁴;X⁴)·Σ_t (3t+1)X^{t(3t+2)} in R[X]/(X^{2r₀+2}). -/
theorem eta27 (h1 : 1 ≤ r0) :
    (tpR K (r0 + r0 + 1)).mul
      ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0)))
          (prodF (tpR K (r0 + r0 + 1)) (fun k => (tpR K (r0 + r0 + 1)).mul
            ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k + k + 1)) ((tpR K (r0 + r0 + 1)).neg (tpR K (r0 + r0 + 1)).one)))
            ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k + k + 1)) ((tpR K (r0 + r0 + 1)).neg (tpR K (r0 + r0 + 1)).one))))
            (r0 + r0 + 2 + r0)))
      ((tpR K (r0 + r0 + 1)).add
        ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0)
          ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0)
            (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0)))
        ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0)
          ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0)
            (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0))))
    = (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) ((r0 + r0 + 1) + (r0 + r0 + 1) + (r0 + r0 + 1)))
        ((tpR K (r0 + r0 + 1)).add (Wt (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 2 + 1)) (Wt (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 2 + 1))) := by
  have hP : ∀ e, r0 + r0 + 1 < e → pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) e = (tpR K (r0 + r0 + 1)).zero :=
    fun e he => X_pow_high K _ e he
  have core := quint_core (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 1) hP (r0 + r0 + 2) (Nat.lt_succ_self _)
  rw [thA_prod, Bj_jac K r0 h1, Z0_pent K r0 h1] at core
  exact core

end Prod

end LibQuintProd

#print axioms LibQuintProd.e_jac
#print axioms LibQuintProd.e_pent_pos
#print axioms LibQuintProd.e_pent_neg
#print axioms LibQuintProd.thA_prod
#print axioms LibQuintProd.Bj_jac
#print axioms LibQuintProd.Z0_pent
#print axioms LibQuintProd.eta27

#print axioms LibQuintProd.tri_dbl
#print axioms LibQuintProd.tri_dbl0
#print axioms LibQuintProd.X4_nil
#print axioms LibQuintProd.sum_tail_zero
