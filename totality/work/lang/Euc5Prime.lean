/-
  lang/Euc5Prime — T49 (ℓ = 5, factorization step 6): **irreducibles of ℤ[ζ_5] are prime**. A unit (norm 1) is
  inverted by u* = cj u·sg2 u·sg3 u; for π irreducible and π | βγ, the gcd d = xπ + yβ (Euc5Gcd) divides π = d e, so
  either d is a unit (then π | γ by Euclid's lemma) or e is a unit (then π | d | β).
    unit_inv, irr_prime
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Euc5Fact

namespace Euc5Prime

open Euc5Bal Euc5Gcd Euc5Dvd Euc5Fact

theorem unit_inv (u : Int × Int × Int × Int) (h : Nq u = 1) : (Cyclo5.cyc5 LibInt.intR).mul u (cst u) = (Cyclo5.cyc5 LibInt.intR).one := by
  rw [bcst, h]
  all_goals exact rfl

/-- **Irreducible ⇒ prime.** -/
theorem irr_prime (p b c : Int × Int × Int × Int) (hp : Irr p) (h : Dvd' p ((Cyclo5.cyc5 LibInt.intR).mul b c)) : Dvd' p b ∨ Dvd' p c :=
  match egcd_exists (nrm b) p b (Nat.le_refl _) with
  | ⟨d, x, y, hd, ⟨e1, he1⟩, ⟨e2, he2⟩⟩ =>
    match hp.2 d e1 he1 with
    | .inl hd1 => .inr (eeuclid p b c ((Cyclo5.cyc5 LibInt.intR).mul (cst d) x) ((Cyclo5.cyc5 LibInt.intR).mul (cst d) y) (by
        rw [show (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (cst d) x) p) ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (cst d) y) b)
            = (Cyclo5.cyc5 LibInt.intR).mul (cst d) ((Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul x p) ((Cyclo5.cyc5 LibInt.intR).mul y b)) by lib_ring, ← hd,
          show (Cyclo5.cyc5 LibInt.intR).mul (cst d) d = (Cyclo5.cyc5 LibInt.intR).mul d (cst d) by lib_ring, unit_inv d hd1]) h)
    | .inr he => .inl ⟨(Cyclo5.cyc5 LibInt.intR).mul (cst e1) e2, by
        have hdp : d = (Cyclo5.cyc5 LibInt.intR).mul p (cst e1) := by
          rw [he1, show (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul d e1) (cst e1) = (Cyclo5.cyc5 LibInt.intR).mul d ((Cyclo5.cyc5 LibInt.intR).mul e1 (cst e1)) by lib_ring, unit_inv e1 he]
          lib_ring
        rw [he2, hdp]
        lib_ring⟩

end Euc5Prime

#print axioms Euc5Prime.unit_inv
#print axioms Euc5Prime.irr_prime
