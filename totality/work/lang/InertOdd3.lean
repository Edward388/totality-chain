/-
  lang/InertOdd3 — T43, cycle 183: y² = x³ + 1 over every field with q ≡ 2 (mod 3) has a = 0; so at inert p ≡ 2 (mod 3)
  a(𝔽_{p^(2M+1)}) = 0 = α^N + β^N (α = i√p, N odd).

    cube_bij      3e = 4h + 1 ⇒ x ↦ x³ is a bijection with inverse x ↦ x^e
    psi_zero_q2   Σ_x χ(x³ + 1) = Σ_y χ(y + 1) = Σ_z χ(z) = 0
    inert_odd3    |F| = p^(2M+1), p = 6t + 5 ⇒ ψ_F(1) = 0

  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.InertPow3
import lang.InertAll

namespace InertOdd3

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor

variable {R : Type} [DecidableEq R] (F : FinField.FF R)

theorem cube_inv (e : Nat) (he : 3 * e = 4 * F.h + 1) (x : R) : pw F.K (pw F.K x 3) e = x := by
  rw [TwoPower.pwpow, he]
  by_cases hx : x = F.K.zero
  · rw [hx]; exact HasseCM.pw_zero_succ F.K _
  · rw [show 4 * F.h + 1 = 2 * F.h + 2 * F.h + 1 by lib_nat, HasseCM.pw_add', HasseCM.pw_add', FinCyclic.fermat_ff F x hx,
      F.K.one_mul, F.K.one_mul]
    exact F.K.one_mul x

theorem cube_inv' (e : Nat) (he : 3 * e = 4 * F.h + 1) (x : R) : pw F.K (pw F.K x e) 3 = x := by
  rw [TwoPower.pwpow, Nat.mul_comm, ← TwoPower.pwpow]; exact cube_inv F e he x

theorem psi_zero_q2 (e : Nat) (he : 3 * e = 4 * F.h + 1) : FinCubic.psi F F.K.one = 0 := by
  show sumK LibInt.intR (fun x => FinField.chi F (F.K.add (FinCubic.cube F x) F.K.one)) F.els = 0
  have hc : ∀ x, FinCubic.cube F x = pw F.K x 3 := fun x => by
    show F.K.mul x (F.K.mul x x) = F.K.mul (F.K.mul (F.K.mul F.K.one x) x) x; lib_ring
  rw [sumK_ext LibInt.intR _ (fun x => (fun y => FinField.chi F (F.K.add y F.K.one)) (pw F.K x 3)) (fun x => by rw [hc])]
  refine Eq.trans (reindex LibInt.intR F.els F.comp (fun x => pw F.K x 3) (fun x => pw F.K x e) (cube_inv F e he) (cube_inv' F e he)
    (fun y => FinField.chi F (F.K.add y F.K.one))) ?_
  refine Eq.trans (reindex LibInt.intR F.els F.comp (fun x => F.K.add x F.K.one) (fun x => F.K.add x (F.K.neg F.K.one))
    (fun x => by show F.K.add (F.K.add x F.K.one) (F.K.neg F.K.one) = x; lib_ring)
    (fun x => by show F.K.add (F.K.add x (F.K.neg F.K.one)) F.K.one = x; lib_ring) (FinField.chi F)) ?_
  exact FinField.chi_sum F

/-- **Odd degree at inert p ≡ 2 (mod 3): ψ_F(1) = 0.** -/
theorem inert_odd3 (t : Nat) (M : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (2 * M + 1)) :
    FinCubic.psi F F.K.one = 0 := by
  match InertPow3.one_mod3_pow (Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1)) (Int.ofNat (12 * t * t + 20 * t + 8)) (by
      show Int.ofNat ((2 * (3 * t + 1) + 1 + 1 + 1) * (2 * (3 * t + 1) + 1 + 1 + 1)) = Int.ofNat (3 * (12 * t * t + 20 * t + 8) + 1)
      exact congrArg Int.ofNat (by lib_nat)) M with
  | ⟨f, hf⟩ =>
    rw [← InertPow3.ipow_two] at hf
    have h3 : Int.ofNat (4 * F.h + 1) = 3 * (6 * f * Int.ofNat (2 * t + 1) + 4 * f + 2 * Int.ofNat (2 * t + 1) + 1) := by
      have e1 : Int.ofNat (2 * F.h + 1) = (3 * f + 1) * Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) := hq.trans (by show ipow _ (2 * M) * _ = _; rw [hf])
      have e2 : Int.ofNat (2 * (3 * t + 1) + 1 + 1 + 1) = 3 * Int.ofNat (2 * t + 1) + 2 := congrArg Int.ofNat (by lib_nat)
      have e3 : Int.ofNat (4 * F.h + 1) + 1 = 2 * Int.ofNat (2 * F.h + 1) :=
        congrArg Int.ofNat (show 4 * F.h + 1 + 1 = 2 * (2 * F.h + 1) by lib_nat)
      rw [show Int.ofNat (4 * F.h + 1) = (Int.ofNat (4 * F.h + 1) + 1) + -1 by lib_int, e3, e1, e2]; lib_int
    match EisenUnique.nat_of_three (4 * F.h + 1) _ h3 with
    | ⟨e, he⟩ => exact psi_zero_q2 F e (by rw [he]; lib_nat)

end InertOdd3

#print axioms InertOdd3.cube_inv
#print axioms InertOdd3.cube_inv'
#print axioms InertOdd3.psi_zero_q2
#print axioms InertOdd3.inert_odd3
