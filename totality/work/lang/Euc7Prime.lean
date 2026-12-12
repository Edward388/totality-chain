/-
  lang/Euc7Prime — T49 (ℓ = 7, factorization step 3): **irreducibles of ℤ[ζ_7] are prime**. A unit (norm 1) is
  inverted by adj u (Euc7Nm); for π irreducible and π | βγ, the gcd d = xπ + yβ (Euc7Gcd) divides π = d e, so
  either d is a unit (then π | γ by Euclid's lemma) or e is a unit (then π | d | β).
    unit_inv, irr_prime
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Euc7Fact

namespace Euc7Prime

open Euc7Gal Euc7Nm Euc7Gcd Euc7Dvd Euc7Fact

theorem unit_inv (u : Z7) (h : Euc7Div.NN u = 1) : C7.mul u (adj u) = C7.one := by
  rw [bcst, h]
  all_goals exact rfl

/-- **Irreducible ⇒ prime.** -/
theorem irr_prime (p b c : Z7) (hp : Irr p) (h : Dvd' p (C7.mul b c)) : Dvd' p b ∨ Dvd' p c :=
  match egcd_exists (nrm b) p b (Nat.le_refl _) with
  | ⟨d, x, y, hd, ⟨e1, he1⟩, ⟨e2, he2⟩⟩ =>
    match hp.2 d e1 he1 with
    | .inl hd1 => .inr (eeuclid p b c (C7.mul (adj d) x) (C7.mul (adj d) y) (by
        rw [show C7.add (C7.mul (C7.mul (adj d) x) p) (C7.mul (C7.mul (adj d) y) b)
            = C7.mul (adj d) (C7.add (C7.mul x p) (C7.mul y b)) by lib_ring, ← hd,
          show C7.mul (adj d) d = C7.mul d (adj d) by lib_ring, unit_inv d hd1]) h)
    | .inr he => .inl ⟨C7.mul (adj e1) e2, by
        have hdp : d = C7.mul p (adj e1) := by
          rw [he1, show C7.mul (C7.mul d e1) (adj e1) = C7.mul d (C7.mul e1 (adj e1)) by lib_ring, unit_inv e1 he]
          lib_ring
        rw [he2, hdp]
        lib_ring⟩

end Euc7Prime

#print axioms Euc7Prime.unit_inv
#print axioms Euc7Prime.irr_prime
