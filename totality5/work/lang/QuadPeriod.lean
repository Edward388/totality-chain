/-
  lang/QuadPeriod — T43, cycle 34 (GL1 for quadratic fields): (q/p) depends only on p mod 4q.

  q = g + g + 1 an odd prime, p = h + h + 1, p' = h' + h' + 1 odd primes ≠ q with p' = p + 4q k. Then
    double_inj        a + a = b + b ⇒ a = b
    half_shift        h' = h + 2 q k
    par_shift         (−1)^(h' g) = (−1)^(h g)
    legB_mod_4q       (q/p') = (q/p)
  by quadratic reciprocity (QuadArtin.artin_symbol): (q/p) = (p/q)(−1)^(hg), and (p/q) is periodic mod q
  (QuadArtin.legB_periodic). So the Artin symbol of p in ℚ(√q) is a Dirichlet character mod 4q — with GaussSplit
  (−1, mod 4) and TwoSupp (2, mod 8) these are the prime pieces of Artin reciprocity for every quadratic field.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.QuadArtin

namespace QuadPeriod

open FTAChain QRChain QuadArtin

theorem double_inj (a b : Nat) (h : a + a = b + b) : a = b := by
  cases Nat.lt_or_ge a b with
  | inl hl => exact absurd (h ▸ Nat.add_lt_add hl hl) (Nat.lt_irrefl _)
  | inr hg =>
    cases Nat.lt_or_ge b a with
    | inl hl => exact absurd (h ▸ Nat.add_lt_add hl hl) (Nat.lt_irrefl _)
    | inr hg' => exact Nat.le_antisymm hg' hg

theorem half_shift (h h' q k : Nat) (e : h' + h' + 1 = h + h + 1 + q * (2 * k + 2 * k)) :
    h' = h + q * (2 * k) := by
  apply double_inj
  have e' : h' + h' = h + h + q * (2 * k + 2 * k) := by
    have := Nat.succ.inj (e.trans (Nat.add_right_comm (h + h) 1 _))
    exact this
  rw [e', nleft_distrib, mid4]

theorem par_shift (h g q k : Nat) : par ((h + q * (2 * k)) * g) = par (h * g) := by
  rw [nright_distrib, par_add, nmul_assoc, par_mul q, nmul_assoc 2 k g, par_mul 2, show par 2 = false from rfl]
  cases par q <;> cases par (h * g) <;> rfl

/-- **(q/p) depends only on p mod 4q.** -/
theorem legB_mod_4q (h h' g k : Nat) (hp : Pr (h + h + 1)) (hp' : Pr (h' + h' + 1)) (hq : Pr (g + g + 1))
    (hne : h ≠ g) (hne' : h' ≠ g)
    (e : h' + h' + 1 = h + h + 1 + (g + g + 1) * (2 * k + 2 * k)) :
    legB (h' + h' + 1) (g + g + 1) = legB (h + h + 1) (g + g + 1) := by
  have a := artin_symbol h g hp hq hne
  have a' := artin_symbol h' g hp' hq hne'
  have hq' : legB (g + g + 1) (h' + h' + 1) = legB (g + g + 1) (h + h + 1) := by
    rw [e, legB_periodic]
  have hpar : par (h' * g) = par (h * g) := by
    rw [half_shift h h' (g + g + 1) k e, par_shift]
  rw [hpar, hq'] at a'
  have key : ∀ x y c : Bool, bx x c = bx y c → x = y := by
    intro x y c hxy
    cases x <;> cases y <;> cases c <;> first | rfl | exact Bool.noConfusion hxy
  exact key _ _ _ (a'.trans a.symm)

end QuadPeriod

#print axioms QuadPeriod.double_inj
#print axioms QuadPeriod.half_shift
#print axioms QuadPeriod.par_shift
#print axioms QuadPeriod.legB_mod_4q
