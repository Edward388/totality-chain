/-
  lang/Sept7 — T49, cycle 777 (ℓ = 7, step 7): **the septic product A in terms of three Jacobi sums**.
  For ψ = ph7 ∘ χ (Sept4, any T) with ψ(−1) = 1 and ψ⁷ = 1 off 0, JacRefl gives J(ψ^a, ψ^b) = J(ψ^a, ψ^c) with c ≡ −(a + b) (mod 7):
    mu_gen          ψ^a(x⁻¹) ψ^b(x⁻¹) = ψ^c(x)   when 6(a + b) = 7t + c
    J_2_1, J_3_1, J_4_1, J_1_5   J(ψ², ψ) = J(ψ², ψ⁴), J(ψ³, ψ) = J(ψ³, ψ³), J(ψ⁴, ψ) = J(ψ⁴, ψ²), J(ψ, ψ⁵) = J(ψ, ψ)
    sept_A          A = ∏_{i≤5} J(ψ^i, ψ) = J(ψ, ψ)² · J(ψ², ψ⁴)² · J(ψ³, ψ³)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Sept6
import lang.Quint10

namespace Sept7

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable (n : Nat) {R : Type} (T : CRing R)

theorem psp_mul (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (k : Nat) (x y : Zp (2 * (7 * n + 6) + 1 + 1)) : (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) k) ((ring (2 * (7 * n + 6) + 1 + 1)).mul x y) = (Cyclo7.cyc7 T).mul ((CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) k) x) ((CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) k) y) := by
  unfold CharSumGen.psp; rw [Sept4.psi_mul n T hpr w hw1 hw7, pw_mul]
theorem psp_zero (w : Zp (2 * (7 * n + 6) + 1 + 1)) (k : Nat) : (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) (k + 1)) (ring (2 * (7 * n + 6) + 1 + 1)).zero = (Cyclo7.cyc7 T).zero := by
  unfold CharSumGen.psp; rw [Sept4.psi_zero]; exact HasseCM.pw_zero_succ (Cyclo7.cyc7 T) k
theorem psp_one (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (k : Nat) : (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) k) (ring (2 * (7 * n + 6) + 1 + 1)).one = (Cyclo7.cyc7 T).one := by
  unfold CharSumGen.psp; rw [Sept4.psi_one n T hpr w hw1 hw7]; exact CubicChar.pw_one'' (Cyclo7.cyc7 T) k
theorem psp_neg1 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (k : Nat) : (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) k) ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one) = (Cyclo7.cyc7 T).one := by
  unfold CharSumGen.psp; rw [Sept6.psi_neg1 n T hpr w hw1 hw7]; exact CubicChar.pw_one'' (Cyclo7.cyc7 T) k

theorem mu_gen (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (a b c t : Nat) (h : 6 * ((a + 1) + (b + 1)) = 7 * t + (c + 1)) (x : Zp (2 * (7 * n + 6) + 1 + 1)) :
    (Cyclo7.cyc7 T).mul ((CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) (a + 1)) (CharSumGen.iv (2 * (7 * n + 6)) x)) ((CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) (b + 1)) (CharSumGen.iv (2 * (7 * n + 6)) x)) = (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) (c + 1)) x := by
  unfold CharSumGen.psp
  by_cases hx : x = (ring (2 * (7 * n + 6) + 1 + 1)).zero
  · rw [hx, CharSumGen.iv_zero, Sept4.psi_zero, HasseCM.pw_zero_succ, HasseCM.pw_zero_succ, HasseCM.pw_zero_succ]; lib_ring
  have h7 : pw (Cyclo7.cyc7 T) ((Sept4.psi n T w) x) 7 = (Cyclo7.cyc7 T).one := Sept6.psi7 n T hpr w hw1 hw7 x hx
  rw [← Sept4.psi_inv n T hpr w hw1 hw7, TwoPower.pwpow, TwoPower.pwpow, ← HasseCM.pw_add',
    show (5 + 1) * (a + 1) + (5 + 1) * (b + 1) = 7 * t + (c + 1) from (show (5 + 1) * (a + 1) + (5 + 1) * (b + 1) = 6 * ((a + 1) + (b + 1)) by lib_nat).trans h,
    HasseCM.pw_add', ← TwoPower.pwpow, h7, CubicChar.pw_one'', (Cyclo7.cyc7 T).one_mul]

theorem J_1_psi (w : Zp (2 * (7 * n + 6) + 1 + 1)) : (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (Sept4.psi n T w)) = (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1)) := by
  unfold CharSumGen.J2
  exact sumK_ext (Cyclo7.cyc7 T) _ _ (fun t => by unfold CharSumGen.psp; rw [show pw (Cyclo7.cyc7 T) ((Sept4.psi n T w) ((ring (2 * (7 * n + 6) + 1 + 1)).add (ring (2 * (7 * n + 6) + 1 + 1)).one ((ring (2 * (7 * n + 6) + 1 + 1)).neg t))) 1 = (Sept4.psi n T w) ((ring (2 * (7 * n + 6) + 1 + 1)).add (ring (2 * (7 * n + 6) + 1 + 1)).one ((ring (2 * (7 * n + 6) + 1 + 1)).neg t)) from (Cyclo7.cyc7 T).one_mul _]) _

theorem J_k_psi (w : Zp (2 * (7 * n + 6) + 1 + 1)) (k : Nat) : (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) k) (Sept4.psi n T w)) = (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) k) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1)) := by
  unfold CharSumGen.J2
  exact sumK_ext (Cyclo7.cyc7 T) _ _ (fun t => by unfold CharSumGen.psp; rw [show pw (Cyclo7.cyc7 T) ((Sept4.psi n T w) ((ring (2 * (7 * n + 6) + 1 + 1)).add (ring (2 * (7 * n + 6) + 1 + 1)).one ((ring (2 * (7 * n + 6) + 1 + 1)).neg t))) 1 = (Sept4.psi n T w) ((ring (2 * (7 * n + 6) + 1 + 1)).add (ring (2 * (7 * n + 6) + 1 + 1)).one ((ring (2 * (7 * n + 6) + 1 + 1)).neg t)) from (Cyclo7.cyc7 T).one_mul _]) _

theorem J_2_1 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 2) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1)) = (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 2) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 4)) := by
  rw [JacRefl.jac_refl (Cyclo7.cyc7 T) (2 * (7 * n + 6)) hpr (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 2) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (psp_mul n T hpr w hw1 hw7 2) (psp_mul n T hpr w hw1 hw7 1) (psp_one n T hpr w hw1 hw7 2) (psp_zero n T w 0)
    (psp_zero n T w 1), psp_neg1 n T hpr w hw1 hw7 2, (Cyclo7.cyc7 T).one_mul]
  unfold CharSumGen.J2
  exact sumK_ext (Cyclo7.cyc7 T) _ _ (fun t => congrArg ((Cyclo7.cyc7 T).mul ((CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 2) t)) (mu_gen n T hpr w hw1 hw7 1 0 3 2 rfl _)) _

theorem J_3_1 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 3) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1)) = (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 3) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 3)) := by
  rw [JacRefl.jac_refl (Cyclo7.cyc7 T) (2 * (7 * n + 6)) hpr (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 3) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (psp_mul n T hpr w hw1 hw7 3) (psp_mul n T hpr w hw1 hw7 1) (psp_one n T hpr w hw1 hw7 3) (psp_zero n T w 0)
    (psp_zero n T w 2), psp_neg1 n T hpr w hw1 hw7 3, (Cyclo7.cyc7 T).one_mul]
  unfold CharSumGen.J2
  exact sumK_ext (Cyclo7.cyc7 T) _ _ (fun t => congrArg ((Cyclo7.cyc7 T).mul ((CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 3) t)) (mu_gen n T hpr w hw1 hw7 2 0 2 3 rfl _)) _

theorem J_4_1 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 4) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1)) = (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 4) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 2)) := by
  rw [JacRefl.jac_refl (Cyclo7.cyc7 T) (2 * (7 * n + 6)) hpr (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 4) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (psp_mul n T hpr w hw1 hw7 4) (psp_mul n T hpr w hw1 hw7 1) (psp_one n T hpr w hw1 hw7 4) (psp_zero n T w 0)
    (psp_zero n T w 3), psp_neg1 n T hpr w hw1 hw7 4, (Cyclo7.cyc7 T).one_mul]
  unfold CharSumGen.J2
  exact sumK_ext (Cyclo7.cyc7 T) _ _ (fun t => congrArg ((Cyclo7.cyc7 T).mul ((CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 4) t)) (mu_gen n T hpr w hw1 hw7 3 0 1 4 rfl _)) _

theorem J_1_5 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 5)) = (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1)) := by
  rw [JacRefl.jac_refl (Cyclo7.cyc7 T) (2 * (7 * n + 6)) hpr (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 5) (psp_mul n T hpr w hw1 hw7 1) (psp_mul n T hpr w hw1 hw7 5) (psp_one n T hpr w hw1 hw7 1) (psp_zero n T w 4)
    (psp_zero n T w 0), psp_neg1 n T hpr w hw1 hw7 1, (Cyclo7.cyc7 T).one_mul]
  unfold CharSumGen.J2
  exact sumK_ext (Cyclo7.cyc7 T) _ _ (fun t => congrArg ((Cyclo7.cyc7 T).mul ((CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) t)) (mu_gen n T hpr w hw1 hw7 0 4 0 5 rfl _)) _

/-- **A = J(ψ,ψ)² J(ψ²,ψ⁴)² J(ψ³,ψ³).** -/
theorem sept_A (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : CharSumGen.jpr (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 5 =
    (Cyclo7.cyc7 T).mul ((Cyclo7.cyc7 T).mul ((Cyclo7.cyc7 T).mul (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1)) (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1))) ((Cyclo7.cyc7 T).mul (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 2) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 4)) (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 2) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 4)))) (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 3) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 3)) := by
  show (Cyclo7.cyc7 T).mul ((Cyclo7.cyc7 T).mul ((Cyclo7.cyc7 T).mul ((Cyclo7.cyc7 T).mul ((Cyclo7.cyc7 T).mul (Cyclo7.cyc7 T).one (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1) (Sept4.psi n T w))) (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 2) (Sept4.psi n T w))) (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 3) (Sept4.psi n T w))) (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 4) (Sept4.psi n T w))) (CharSumGen.J2 (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 5) (Sept4.psi n T w)) = _
  rw [J_1_psi n T w, J_k_psi n T w 2, J_k_psi n T w 3, J_k_psi n T w 4, J_k_psi n T w 5, J_2_1 n T hpr w hw1 hw7, J_3_1 n T hpr w hw1 hw7, J_4_1 n T hpr w hw1 hw7,
    Quint10.j2_swap (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 4) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 2), Quint10.j2_swap (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 5) (CharSumGen.psp (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 1), J_1_5 n T hpr w hw1 hw7]
  lib_ring

end Sept7
#print axioms Sept7.psp_mul
#print axioms Sept7.psp_zero
#print axioms Sept7.psp_one
#print axioms Sept7.psp_neg1
#print axioms Sept7.mu_gen
#print axioms Sept7.J_1_psi
#print axioms Sept7.J_k_psi
#print axioms Sept7.J_2_1
#print axioms Sept7.J_3_1
#print axioms Sept7.J_4_1
#print axioms Sept7.J_1_5
#print axioms Sept7.sept_A
