/-
  hodge/RealCharParity.lean — T41 (goal G529b, piece b of the general-proof plan): the factor of the real odd
  character in the Maillet determinant is nonzero, by parity. For any sign pattern s on 0, …, n − 1 (s a = true for
  χ(a) = +1), with sp = Σ_{s a} a and sm = Σ_{¬ s a} a:
    tri_formula     2·(Σ_{a<n} a) + n = n·n
    sp_add_sm       sp + sm = Σ_{a<n} a
    tri_odd         Σ_{a<4q+3} a = 2(4q² + 5q + 1) + 1
    sign_sum_ne     sp ≠ sm for n = 4q + 3,
  i.e. Σ_{a<p} a·χ(a) ≠ 0 for every ±1-valued χ when p ≡ 3 mod 4, in particular B_{1,χ} ≠ 0 for the quadratic
  character. Lean 4 core plus lib/NatNorm and bsd/TorsionImage (odd_ne_even, half_cancel).
-/
import lib.NatNorm
import bsd.TorsionImage

namespace RealCharParity

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

theorem tri_formula : ∀ n, 2 * tri n + n = n * n
  | 0 => rfl
  | n + 1 => by
    have ih := tri_formula n
    have e1 : 2 * (tri n + n) + (n + 1) = (2 * tri n + n) + (n + n + 1) :=
      NatNorm.sound [tri n, n]
        (.add (.mul (.lit 2) (.add (.var 0) (.var 1))) (.add (.var 1) (.lit 1)))
        (.add (.add (.mul (.lit 2) (.var 0)) (.var 1)) (.add (.add (.var 1) (.var 1)) (.lit 1))) rfl
    have e2 : n * n + (n + n + 1) = (n + 1) * (n + 1) :=
      NatNorm.sound [n]
        (.add (.mul (.var 0) (.var 0)) (.add (.add (.var 0) (.var 0)) (.lit 1)))
        (.mul (.add (.var 0) (.lit 1)) (.add (.var 0) (.lit 1))) rfl
    show 2 * (tri n + n) + (n + 1) = (n + 1) * (n + 1)
    rw [e1, ih, e2]

theorem cancel_r : ∀ m a b : Nat, a + m = b + m → a = b
  | 0, _, _, h => h
  | m + 1, a, b, h => cancel_r m a b (Nat.succ.inj h)

theorem tri_odd (q : Nat) : tri (4 * q + 3) = 2 * (4 * q * q + 5 * q + 1) + 1 := by
  have f := tri_formula (4 * q + 3)
  have e : (4 * q + 3) * (4 * q + 3) = 2 * ((4 * q + 3) * (2 * q + 1)) + (4 * q + 3) :=
    NatNorm.sound [q]
      (.mul (.add (.mul (.lit 4) (.var 0)) (.lit 3)) (.add (.mul (.lit 4) (.var 0)) (.lit 3)))
      (.add (.mul (.lit 2) (.mul (.add (.mul (.lit 4) (.var 0)) (.lit 3)) (.add (.mul (.lit 2) (.var 0)) (.lit 1))))
        (.add (.mul (.lit 4) (.var 0)) (.lit 3))) rfl
  rw [e] at f
  have g := TorsionImage.half_cancel _ _ (cancel_r _ _ _ f)
  rw [g]
  exact NatNorm.sound [q]
    (.mul (.add (.mul (.lit 4) (.var 0)) (.lit 3)) (.add (.mul (.lit 2) (.var 0)) (.lit 1)))
    (.add (.mul (.lit 2) (.add (.add (.mul (.mul (.lit 4) (.var 0)) (.var 0)) (.mul (.lit 5) (.var 0))) (.lit 1))) (.lit 1)) rfl

/-- Σ_{a<n, s a} a -/
def sp (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => sp s n + cond (s n) n 0

/-- Σ_{a<n, ¬ s a} a -/
def sm (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => sm s n + cond (s n) 0 n

theorem sp_add_sm (s : Nat → Bool) : ∀ n, sp s n + sm s n = tri n
  | 0 => rfl
  | n + 1 => by
    have ih := sp_add_sm s n
    show (sp s n + cond (s n) n 0) + (sm s n + cond (s n) 0 n) = tri n + n
    rw [← ih]
    cases (s n) with
    | true =>
      exact NatNorm.sound [sp s n, sm s n, n]
        (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.lit 0))) (.add (.add (.var 0) (.var 1)) (.var 2)) rfl
    | false =>
      exact NatNorm.sound [sp s n, sm s n, n]
        (.add (.add (.var 0) (.lit 0)) (.add (.var 1) (.var 2))) (.add (.add (.var 0) (.var 1)) (.var 2)) rfl

/-- **Parity**: for n = 4q + 3 the signed sum Σ_{a<n} a·χ(a) is odd, so sp ≠ sm. -/
theorem sign_sum_ne (s : Nat → Bool) (q : Nat) : sp s (4 * q + 3) ≠ sm s (4 * q + 3) := fun h => by
  have t := sp_add_sm s (4 * q + 3)
  rw [tri_odd q, ← h] at t
  have e : sp s (4 * q + 3) + sp s (4 * q + 3) = 2 * sp s (4 * q + 3) :=
    NatNorm.sound [sp s (4 * q + 3)] (.add (.var 0) (.var 0)) (.mul (.lit 2) (.var 0)) rfl
  rw [e] at t
  exact TorsionImage.odd_ne_even _ _ t.symm

end RealCharParity

#print axioms RealCharParity.tri_formula
#print axioms RealCharParity.cancel_r
#print axioms RealCharParity.tri_odd
#print axioms RealCharParity.sp_add_sm
#print axioms RealCharParity.sign_sum_ne
