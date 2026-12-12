/-
  lang/Quint10 — T49, cycle 758 (ℓ = 5 symbol project, step 10): **the product A of Quint7–9 in terms of two Jacobi sums**.
  For ψ = ph5 ∘ χ (Quint6, values in T[ζ₅], any commutative ring T), ψ(−1) = 1, ψ⁵ = 1 off 0:
    j2_swap        J(a, b) = J(b, a)                                  (t ↦ 1 − t, any E)
    psi5           ψ(x)⁵ = 1 (x ≠ 0)
    J_31           J(ψ³, ψ) = J(ψ, ψ)                                 (swap, JacRefl with conj(ψ⁴) = ψ)
    J_21           J(ψ², ψ) = J(ψ², ψ²)                               (JacRefl with conj(ψ³) = ψ²)
    quint_A        A = J(ψ, ψ) J(ψ², ψ) J(ψ³, ψ) = J(ψ, ψ)² J(ψ², ψ²)
  so the quintic residue criteria read ψ(q) = (J(ψ,ψ)² J(ψ²,ψ²))^(m+1) p^m etc.; J(ψ²,ψ²) is the image of σ₂ J(χ,χ).
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Quint9
import lang.JacRefl

namespace Quint10

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

section Gen
variable {S : Type} (E : CRing S) (j : Nat)

/-- J(a, b) = J(b, a). -/
theorem j2_swap (a b : Zp (j + 1 + 1) → S) : J2 E j a b = J2 E j b a := by
  have hre : sumK E (fun t => E.mul (a ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t))) (b ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)))))) (LL j)
      = sumK E (fun t => E.mul (a t) (b ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)))) (LL j) :=
    reindex E _ (CMInert.complete_allZ (j + 1 + 1) E) (fun t => (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)) (fun t => (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t))
      (fun t => by lib_ring) (fun t => by lib_ring) (fun t => E.mul (a t) (b ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t))))
  unfold J2
  rw [← hre]
  exact sumK_ext E _ _ (fun t => by rw [show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t))) = t by lib_ring, E.mul_comm]) _
end Gen

variable (n : Nat) {R : Type} (T : CRing R)

theorem psi5 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x : Zp (2 * (5 * n + 4) + 1 + 1)) (hx : x ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) : pw (Cyclo5.cyc5 T) ((Quint6.psi n T w) x) 5 = (Cyclo5.cyc5 T).one := by
  show (Cyclo5.cyc5 T).mul (pw (Cyclo5.cyc5 T) ((Quint6.psi n T w) x) (3 + 1)) ((Quint6.psi n T w) x) = (Cyclo5.cyc5 T).one
  rw [Quint6.psi_inv n T hpr w hw1 hw5, ← Quint6.psi_mul n T hpr w hw1 hw5, CharSumGen.iv_mul (2 * (5 * n + 4)) hpr x hx, Quint6.psi_one n T hpr w hw1 hw5]

theorem psi_neg1 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : (Quint6.psi n T w) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) = (Cyclo5.cyc5 T).one := by
  unfold Quint6.psi; rw [Quint4.chi5_neg1 n hpr w hw1 hw5, Quint6.ph5_one]

theorem psp_mul (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (k : Nat) (x y : Zp (2 * (5 * n + 4) + 1 + 1)) : (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) k) ((ring (2 * (5 * n + 4) + 1 + 1)).mul x y) = (Cyclo5.cyc5 T).mul ((CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) k) x) ((CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) k) y) := by
  unfold CharSumGen.psp; rw [Quint6.psi_mul n T hpr w hw1 hw5, pw_mul]

theorem psp_zero (w : Zp (2 * (5 * n + 4) + 1 + 1)) (k : Nat) : (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) (k + 1)) (ring (2 * (5 * n + 4) + 1 + 1)).zero = (Cyclo5.cyc5 T).zero := by
  unfold CharSumGen.psp; rw [Quint6.psi_zero]; exact HasseCM.pw_zero_succ (Cyclo5.cyc5 T) k

theorem psp_neg1 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (k : Nat) : (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) k) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) = (Cyclo5.cyc5 T).one := by
  unfold CharSumGen.psp; rw [psi_neg1 n T hpr w hw1 hw5]; exact CubicChar.pw_one'' (Cyclo5.cyc5 T) k

theorem muA (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x : Zp (2 * (5 * n + 4) + 1 + 1)) : (Cyclo5.cyc5 T).mul ((Quint6.psi n T w) (CharSumGen.iv (2 * (5 * n + 4)) x)) ((CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 3) (CharSumGen.iv (2 * (5 * n + 4)) x)) = (Quint6.psi n T w) x := by
  unfold CharSumGen.psp
  rw [(Cyclo5.cyc5 T).mul_comm, show (Cyclo5.cyc5 T).mul (pw (Cyclo5.cyc5 T) ((Quint6.psi n T w) (CharSumGen.iv (2 * (5 * n + 4)) x)) 3) ((Quint6.psi n T w) (CharSumGen.iv (2 * (5 * n + 4)) x)) = pw (Cyclo5.cyc5 T) ((Quint6.psi n T w) (CharSumGen.iv (2 * (5 * n + 4)) x)) (3 + 1) from rfl,
    Quint6.psi_inv n T hpr w hw1 hw5, CharSumGen.iv_iv (2 * (5 * n + 4)) hpr]

theorem muB (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x : Zp (2 * (5 * n + 4) + 1 + 1)) : (Cyclo5.cyc5 T).mul ((CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2) (CharSumGen.iv (2 * (5 * n + 4)) x)) ((Quint6.psi n T w) (CharSumGen.iv (2 * (5 * n + 4)) x)) = (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2) x := by
  unfold CharSumGen.psp
  rw [show (Cyclo5.cyc5 T).mul (pw (Cyclo5.cyc5 T) ((Quint6.psi n T w) (CharSumGen.iv (2 * (5 * n + 4)) x)) 2) ((Quint6.psi n T w) (CharSumGen.iv (2 * (5 * n + 4)) x)) = pw (Cyclo5.cyc5 T) ((Quint6.psi n T w) (CharSumGen.iv (2 * (5 * n + 4)) x)) 3 from rfl]
  by_cases hx : x = (ring (2 * (5 * n + 4) + 1 + 1)).zero
  · rw [hx, CharSumGen.iv_zero, Quint6.psi_zero]
    exact (HasseCM.pw_zero_succ (Cyclo5.cyc5 T) 2).trans (HasseCM.pw_zero_succ (Cyclo5.cyc5 T) 1).symm
  rw [← Quint6.psi_inv n T hpr w hw1 hw5, TwoPower.pwpow, show (3 + 1) * 3 = 5 * 2 + 2 by rfl, HasseCM.pw_add', ← TwoPower.pwpow, psi5 n T hpr w hw1 hw5 x hx,
    CubicChar.pw_one'', (Cyclo5.cyc5 T).one_mul]

theorem J_11 : (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 1) (Quint6.psi n T w)) = (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) (Quint6.psi n T w)) := by
  unfold CharSumGen.J2
  exact sumK_ext (Cyclo5.cyc5 T) _ _ (fun t => by unfold CharSumGen.psp; rw [show pw (Cyclo5.cyc5 T) ((Quint6.psi n T w) t) 1 = (Quint6.psi n T w) t from (Cyclo5.cyc5 T).one_mul _]) _

theorem J_31 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 3) (Quint6.psi n T w)) = (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) (Quint6.psi n T w)) := by
  rw [j2_swap, JacRefl.jac_refl (Cyclo5.cyc5 T) (2 * (5 * n + 4)) hpr (Quint6.psi n T w) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 3) (Quint6.psi_mul n T hpr w hw1 hw5) (psp_mul n T hpr w hw1 hw5 3)
    (Quint6.psi_one n T hpr w hw1 hw5) (psp_zero n T w 2) (Quint6.psi_zero n T w), psi_neg1 n T hpr w hw1 hw5, (Cyclo5.cyc5 T).one_mul]
  unfold CharSumGen.J2
  exact sumK_ext (Cyclo5.cyc5 T) _ _ (fun t => congrArg ((Cyclo5.cyc5 T).mul ((Quint6.psi n T w) t)) (muA n T hpr w hw1 hw5 _)) _

theorem J_21 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2) (Quint6.psi n T w)) = (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2)) := by
  rw [JacRefl.jac_refl (Cyclo5.cyc5 T) (2 * (5 * n + 4)) hpr (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2) (Quint6.psi n T w) (psp_mul n T hpr w hw1 hw5 2) (Quint6.psi_mul n T hpr w hw1 hw5)
    (by unfold CharSumGen.psp; rw [Quint6.psi_one n T hpr w hw1 hw5]; exact CubicChar.pw_one'' (Cyclo5.cyc5 T) 2)
    (Quint6.psi_zero n T w) (psp_zero n T w 1), psp_neg1 n T hpr w hw1 hw5 2, (Cyclo5.cyc5 T).one_mul]
  unfold CharSumGen.J2
  exact sumK_ext (Cyclo5.cyc5 T) _ _ (fun t => congrArg ((Cyclo5.cyc5 T).mul ((CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2) t)) (muB n T hpr w hw1 hw5 _)) _

/-- **A = J(ψ,ψ)J(ψ²,ψ)J(ψ³,ψ) = J(ψ,ψ)² J(ψ²,ψ²).** -/
theorem quint_A (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : CharSumGen.jpr (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 3 = (Cyclo5.cyc5 T).mul ((Cyclo5.cyc5 T).mul (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) (Quint6.psi n T w)) (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) (Quint6.psi n T w))) (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2)) := by
  show (Cyclo5.cyc5 T).mul ((Cyclo5.cyc5 T).mul ((Cyclo5.cyc5 T).mul (Cyclo5.cyc5 T).one (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 1) (Quint6.psi n T w))) (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2) (Quint6.psi n T w))) (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 3) (Quint6.psi n T w)) = _
  rw [J_11, J_21 n T hpr w hw1 hw5, J_31 n T hpr w hw1 hw5]; lib_ring

end Quint10

#print axioms Quint10.j2_swap
#print axioms Quint10.psi5
#print axioms Quint10.psi_neg1
#print axioms Quint10.psp_mul
#print axioms Quint10.psp_zero
#print axioms Quint10.psp_neg1
#print axioms Quint10.muA
#print axioms Quint10.muB
#print axioms Quint10.J_11
#print axioms Quint10.J_31
#print axioms Quint10.J_21
#print axioms Quint10.quint_A
