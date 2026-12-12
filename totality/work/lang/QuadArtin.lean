/-
  lang/QuadArtin — T43, cycle 20 (GL1 over ℚ for the quadratic field ℚ(√q*)): the Artin symbol is a Dirichlet
  character modulo q.

  p = h + h + 1, q = g + g + 1 distinct odd primes. The Frobenius of p in Gal(ℚ(√q*)/ℚ), q* = (−1)^g q, is
      F(p) = (q/p) · (−1/p)^g = (q/p) · (−1)^(h g)          (Euler: (−1/p) = (−1)^h)
  written with Booleans as bx (legB p q) (par (h g)). From quadratic reciprocity (QRChain.qr_law):
    artin_symbol    F(p) = (p/q)
    legB_periodic   (p/q) depends only on p mod q
    artin_periodic  p ≡ p' (mod q) ⇒ F(p) = F(p')
  So the eigen-system p ↦ F(p) is fixed by place ∘ read of Recip1 with N = q: GL1 reciprocity for ℚ(√q*).

  Lean 4 core only, proofs by hand, no axioms.
-/
import QRChain

namespace QuadArtin

open FTAChain FrobChain QRChain

theorem bx_solve (a b c : Bool) (h : bx a b = c) : bx a c = b := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact Bool.noConfusion h

/-- **The Artin symbol of p in ℚ(√q*) is (p/q).** -/
theorem artin_symbol (h g : Nat) (hp : Pr (h + h + 1)) (hq : Pr (g + g + 1)) (hne : h ≠ g) :
    bx (legB (h + h + 1) (g + g + 1)) (par (h * g)) = legB (g + g + 1) (h + h + 1) :=
  bx_solve _ _ _ (qr_law h g hp hq hne)

theorem bool_eq_of_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) (fun e => Bool.noConfusion e)
  · exact absurd (h.mp rfl) (fun e => Bool.noConfusion e)
  · rfl

/-- **The Legendre symbol (p/q) depends only on p mod q.** -/
theorem legB_periodic (g a k : Nat) : legB (g + g + 1) (a + (g + g + 1) * k) = legB (g + g + 1) a := by
  have hr : rem (g + g + 1) (a + (g + g + 1) * k) = rem (g + g + 1) a :=
    rem_add_dv (g + g) a _ ⟨k, nmul_comm _ _⟩
  apply bool_eq_of_iff
  exact ⟨fun h1 => (legB_iff (g + g) a).mpr (match (legB_iff (g + g) _).mp h1 with
          | ⟨x, hx⟩ => ⟨x, hx.trans hr⟩),
         fun h2 => (legB_iff (g + g) _).mpr (match (legB_iff (g + g) a).mp h2 with
          | ⟨x, hx⟩ => ⟨x, hx.trans hr.symm⟩)⟩

/-- **GL1 reciprocity for ℚ(√q*)**: primes congruent mod q have the same Frobenius. -/
theorem artin_periodic (h h' g k : Nat) (hp : Pr (h + h + 1)) (hp' : Pr (h' + h' + 1)) (hq : Pr (g + g + 1))
    (hne : h ≠ g) (hne' : h' ≠ g) (hcong : h' + h' + 1 = h + h + 1 + (g + g + 1) * k) :
    bx (legB (h' + h' + 1) (g + g + 1)) (par (h' * g)) = bx (legB (h + h + 1) (g + g + 1)) (par (h * g)) := by
  rw [artin_symbol h' g hp' hq hne', artin_symbol h g hp hq hne, hcong, legB_periodic]

end QuadArtin

#print axioms QuadArtin.bx_solve
#print axioms QuadArtin.artin_symbol
#print axioms QuadArtin.bool_eq_of_iff
#print axioms QuadArtin.legB_periodic
#print axioms QuadArtin.artin_periodic
