/-
  lib/NormIrr.lean — T46 shared library (G1656, G1657): divisibility and the norm in ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1).

    norm_dvd       A ∣ B ⇒ N(B) = N(A)·N(C)
    norm_assoc     B = uA, u a unit ⇒ N(B) = N(A) ∨ N(B) = −N(A)
    natAbs_mul'    |xy| = |x||y| (sign cases, no axioms)
    unit_abs       |x| = 1 ⇒ x = 1 ∨ x = −1
    prime_factor   |xy| = p prime ⇒ |x| = 1 ∨ |y| = 1
    norm_irr       |N(A)| prime, A = BC ⇒ B or C is a unit
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormUnit
import lib.PiPrime

namespace LibNormIrr
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibNormPhi

variable (n : Nat)

theorem norm_dvd (hn : 1 ≤ n) (A B C : TP Int n) (h : B = (phiR n).mul A C) :
    nP n B = LibInt.intR.mul (nP n A) (nP n C) := by rw [h, nP_mul n hn]

theorem norm_assoc (hn : 1 ≤ n) (A u v : TP Int n) (huv : (phiR n).mul u v = (phiR n).one) :
    nP n ((phiR n).mul u A) = nP n A ∨ nP n ((phiR n).mul u A) = LibInt.intR.neg (nP n A) := by
  rw [nP_mul n hn]
  cases LibNormPhi.nP_unit n hn u v huv with
  | inl h => exact Or.inl (by rw [h]; generalize nP n A = x; show LibInt.intR.mul LibInt.intR.one x = x; lib_ring)
  | inr h => exact Or.inr (by rw [h]; generalize nP n A = x; show LibInt.intR.mul (LibInt.intR.neg LibInt.intR.one) x = _; lib_ring)

theorem natAbs_negOfNat : ∀ m : Nat, (Int.negOfNat m).natAbs = m
  | 0 => rfl
  | _ + 1 => rfl

theorem natAbs_mul' : ∀ x y : Int, (x * y).natAbs = x.natAbs * y.natAbs
  | .ofNat _, .ofNat _ => rfl
  | .ofNat a, .negSucc b => natAbs_negOfNat (a * (b + 1))
  | .negSucc a, .ofNat b => natAbs_negOfNat ((a + 1) * b)
  | .negSucc _, .negSucc _ => rfl

theorem unit_abs (x : Int) (h : x.natAbs = 1) : x = 1 ∨ x = -1 := by
  cases Int.natAbs_eq x with
  | inl e => exact Or.inl (by rw [e, h]; rfl)
  | inr e => exact Or.inr (by rw [e, h]; rfl)

theorem prime_factor (x y : Int) (p : Nat) (hp : LibPrimePow.Prime p) (h : (x * y).natAbs = p) :
    x.natAbs = 1 ∨ y.natAbs = 1 := by
  rw [natAbs_mul'] at h
  cases hp.2 x.natAbs ⟨y.natAbs, h.symm⟩ with
  | inl e => exact Or.inl e
  | inr e =>
    refine Or.inr (Nat.eq_of_mul_eq_mul_left (Nat.lt_trans Nat.zero_lt_one hp.1) ?_)
    rw [← e, h, e, Nat.mul_one]

/-- **|N(A)| prime ⇒ A is irreducible.** -/
theorem norm_irr (hn : 1 ≤ n) (A B C : TP Int n) (p : Nat) (hp : LibPrimePow.Prime p) (hA : (nP n A).natAbs = p)
    (h : A = (phiR n).mul B C) :
    (∃ B' : TP Int n, (phiR n).mul B B' = (phiR n).one) ∨ (∃ C' : TP Int n, (phiR n).mul C C' = (phiR n).one) := by
  rw [h, nP_mul n hn] at hA
  cases prime_factor _ _ p hp hA with
  | inl hb => exact Or.inl ((LibNormUnit.phi_unit_iff n hn B).2 (unit_abs _ hb))
  | inr hc => exact Or.inr ((LibNormUnit.phi_unit_iff n hn C).2 (unit_abs _ hc))

end LibNormIrr

#print axioms LibNormIrr.norm_dvd
#print axioms LibNormIrr.norm_assoc
#print axioms LibNormIrr.natAbs_negOfNat
#print axioms LibNormIrr.natAbs_mul'
#print axioms LibNormIrr.unit_abs
#print axioms LibNormIrr.prime_factor
#print axioms LibNormIrr.norm_irr
