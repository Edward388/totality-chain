/-
  lib/Cl6Prod.lean — T46 shared library (G1092d): the classical identity (q;q)⁵ = (q²;q²)² · Σ_{t∈ℤ}(6t+1) q^{t(3t+1)/2}, truncated.

  In R[X]/(X^{2r₀+2}) (r₀ ≥ 1, any commutative ring, r = 2r₀ + 1, n = 2r₀ + 2):
    cl6_prod   (X;X)_r⁵ = (X²;X²)_{r₀}² · Σ_{|t|≤n} (6t+1) X^{t(3t+1)/2}
  Chain: Cl6Core.cl6_core + JacobiCube.jacobi_cube ((X;X)³) + QuintProd.thA_prod (φ(−X)) + PentSubst.pent_subst at X² + EtaQuot.even_split.
  (Equivalently Σ(6n+1)q^{n(3n+1)/2} = (q;q)⁵/(q²;q²)², the q-derivative of the quintuple product at z = 1.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Cl6Core
import lib.EtaQuot

namespace LibCl6Prod
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibCl6Term LibCl6Core LibQBinom LibJTPFinite
  LibTPoly LibTPChar LibQPoch LibQuintW LibQuintProd LibPentSubst LibJacobiCube LibEtaQuot

variable {R : Type} (K : CRing R) (r0 : Nat)

theorem Jn_jac :
    Jn (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 2)
      = (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 1))
          ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 1)) (qp (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 1))) := by
  rw [jacobi_cube K (r0 + r0 + 1)]
  unfold Jn
  rw [show r0 + r0 + 1 + (r0 + r0 + 1) + 2 + 1 = (r0 + r0 + 2) + (r0 + r0 + 3) by lib_nat]
  refine (sum_tail_zero (tpR K (r0 + r0 + 1)) _ (r0 + r0 + 2) (r0 + r0 + 3) (fun j _ => ?_)).symm
  show (tpR K (r0 + r0 + 1)).mul _ ((tpR K (r0 + r0 + 1)).mul _ (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (tri (r0 + r0 + 2 + j + 1)))) = _
  rw [X_pow_high K _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ j))
    (Nat.le_of_succ_le_succ (LibJacobiDiag.tri_ge (r0 + r0 + 2 + j + 1))))]
  lib_ring

theorem e_d_pos (k : Nat) : 2 * (tri k + tri k + tri k + (k + k)) = D0 (Int.ofNat k) := by
  show _ = k * (3 * k + 1)
  rw [show k * (3 * k + 1) = 3 * (k * k) + k by lib_nat, ← tri_dbl0 k]; lib_nat

theorem e_d_neg (k : Nat) : 2 * (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1)) = D0 (- Int.ofNat (k + 1)) := by
  show _ = (k + 1) * (3 * k + 2)
  rw [show (k + 1) * (3 * k + 2) = 3 * (k * (k + 1)) + 2 * (k + 1) by lib_nat, ← tri_dbl k]; lib_nat

theorem Zd_pent (h1 : 1 ≤ r0) :
    Zd (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) D0 ((r0 + r0 + 2) + (r0 + r0 + 2))
      = qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 2) ((r0 + r0 + 1) + (r0 + r0 + 1) + (r0 + r0 + 1)) := by
  let T := tpR K (r0 + r0 + 1)
  let Xx := X K (r0 + r0 + 1)
  rw [pent_subst K r0 (r0 + r0 + 1) (pw T Xx 2) (X2_nil K r0 (r0 + 1) (Nat.lt_succ_self r0)) h1]
  unfold Zd
  rw [zs_halves]
  have hp : sum (toSemi T) (fun i => T.mul (sg T (Int.ofNat i)) (pw T Xx (D0 (Int.ofNat i)))) (rng ((r0 + r0 + 2) + (r0 + r0 + 2) + 1))
      = sum (toSemi T) (fun i => T.mul (sg T (Int.ofNat i)) (pw T Xx (D0 (Int.ofNat i)))) (rng (r0 + r0 + 1 + 1)) := by
    rw [show (r0 + r0 + 2) + (r0 + r0 + 2) + 1 = (r0 + r0 + 1 + 1) + (r0 + r0 + 3) by lib_nat]
    apply sum_tail_zero T
    intro j _
    show T.mul _ (pw T Xx ((r0 + r0 + 1 + 1 + j) * (3 * (r0 + r0 + 1 + 1 + j) + 1))) = T.zero
    rw [X_pow_high K _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (r0 + r0 + 1)) (Nat.le_add_right _ j))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))]
    lib_ring
  have hn : sum (toSemi T) (fun i => T.mul (sg T (- Int.ofNat (i + 1))) (pw T Xx (D0 (- Int.ofNat (i + 1))))) (rng ((r0 + r0 + 2) + (r0 + r0 + 2)))
      = sum (toSemi T) (fun i => T.mul (sg T (- Int.ofNat (i + 1))) (pw T Xx (D0 (- Int.ofNat (i + 1))))) (rng (r0 + r0 + 1 + 1)) := by
    rw [show (r0 + r0 + 2) + (r0 + r0 + 2) = (r0 + r0 + 1 + 1) + (r0 + r0 + 2) by lib_nat]
    apply sum_tail_zero T
    intro j _
    rw [show - Int.ofNat (r0 + r0 + 1 + 1 + j + 1) = Int.negSucc (r0 + r0 + 1 + 1 + j) from rfl]
    show T.mul _ (pw T Xx ((r0 + r0 + 1 + 1 + j + 1) * (3 * (r0 + r0 + 1 + 1 + j) + 2))) = T.zero
    rw [X_pow_high K _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (r0 + r0 + 1)) (Nat.le_trans (Nat.le_add_right _ j) (Nat.le_succ _)))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))]
    lib_ring
  rw [hp, hn]
  exact congr (congrArg T.add (sum_ext (toSemi T) _ _ (fun k => by
      show T.mul (pw T (T.neg T.one) k) (pw T Xx (D0 (Int.ofNat k))) = T.mul (pw T (T.neg T.one) k) (pw T (pw T Xx 2) (tri k + tri k + tri k + (k + k)))
      rw [LibMacMahon.pw_pw, e_d_pos]) _))
    (sum_ext (toSemi T) _ _ (fun k => by
      show T.mul (pw T (T.neg T.one) (k + 1)) (pw T Xx (D0 (- Int.ofNat (k + 1))))
        = T.mul (pw T (T.neg T.one) (k + 1)) (pw T (pw T Xx 2) (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1)))
      rw [LibMacMahon.pw_pw, e_d_neg]) _)

/-- **(X;X)⁵ = (X²;X²)² · Σ_t (6t+1) X^{t(3t+1)/2}** in R[X]/(X^{2r₀+2}). -/
theorem cl6_prod (h1 : 1 ≤ r0) :
    (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 1))
      ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 1))
        ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 1))
          ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 1)) (qp (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 1)))))
    = (tpR K (r0 + r0 + 1)).mul
        ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 2) r0)
          (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 2) r0))
        (S6 (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 2)) := by
  let T := tpR K (r0 + r0 + 1)
  let Xx := X K (r0 + r0 + 1)
  have hP : ∀ e, r0 + r0 + 1 < e → pw T Xx e = T.zero := fun e he => X_pow_high K _ e he
  have core := cl6_core T Xx (r0 + r0 + 1) hP (r0 + r0 + 2) (Nat.lt_succ_self _)
  have hth : thB' T Xx (r0 + r0 + 2) = thA T Xx (r0 + r0 + 2) := rfl
  rw [Jn_jac, hth, thA_prod, Zd_pent K r0 h1] at core
  -- (X²;X²) at every length ≥ r₀ is the same; (X;X) at every length ≥ r is the same
  have hE1 : qp T (pw T Xx 2) ((r0 + r0 + 1) + (r0 + r0 + 1) + (r0 + r0 + 1)) = qp T (pw T Xx 2) r0 := by
    rw [show (r0 + r0 + 1) + (r0 + r0 + 1) + (r0 + r0 + 1) = r0 + (r0 + r0 + r0 + r0 + r0 + 3) by lib_nat]
    exact LibJTPSum.qp_tail T (pw T Xx 2) r0 (X2_nil K r0) _
  have hE2 : qp T (pw T Xx 2) (r0 + r0 + 2 + r0) = qp T (pw T Xx 2) r0 := by
    rw [show r0 + r0 + 2 + r0 = r0 + (r0 + r0 + 2) by lib_nat]
    exact LibJTPSum.qp_tail T (pw T Xx 2) r0 (X2_nil K r0) _
  have hXX : T.mul Xx Xx = pw T Xx 2 := by show _ = T.mul (T.mul T.one Xx) Xx; lib_ring
  have hQ2 : qp T (T.mul Xx Xx) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0)) = qp T (pw T Xx 2) r0 := by
    rw [hXX, show (r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0) = r0 + (r0 + r0 + r0 + r0 + r0 + 4) by lib_nat]
    exact LibJTPSum.qp_tail T (pw T Xx 2) r0 (X2_nil K r0) _
  have hPr : prodF T (fun k => T.mul (T.add T.one (T.mul (pw T Xx (k + k + 1)) (T.neg T.one))) (T.add T.one (T.mul (pw T Xx (k + k + 1)) (T.neg T.one)))) (r0 + r0 + 2 + r0)
      = T.mul (oddP T Xx (r0 + r0 + 2 + r0)) (oddP T Xx (r0 + r0 + 2 + r0)) := by
    rw [prodF_mul]
    unfold oddP
    rw [prodF_ext T _ (fun k => sub T T.one (pw T Xx (k + k + 1))) (fun k => by show _ = T.add T.one (T.neg _); lib_ring) _]
  have hF : qp T Xx ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0)) = qp T Xx (r0 + r0 + 1) := by
    rw [show (r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0) = (r0 + r0 + 1) + (r0 + r0 + r0 + r0 + 3) by lib_nat]
    exact LibJTPSum.qp_tail T Xx (r0 + r0 + 1) (fun n hn => X_pow_high K _ n hn) _
  have hsplit := even_split T Xx (r0 + r0 + 2 + r0)
  rw [hF, hE2] at hsplit
  rw [hQ2, hPr, hE1, hsplit] at core
  rw [hsplit]
  generalize qp T (pw T Xx 2) r0 = E at core ⊢
  generalize oddP T Xx (r0 + r0 + 2 + r0) = A at core ⊢
  generalize S6 T Xx (r0 + r0 + 2) = S at core ⊢
  lib_lcz T [core] [E]

end LibCl6Prod

#print axioms LibCl6Prod.Jn_jac
#print axioms LibCl6Prod.Zd_pent
#print axioms LibCl6Prod.cl6_prod

#print axioms LibCl6Prod.e_d_pos
#print axioms LibCl6Prod.e_d_neg
