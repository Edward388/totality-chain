/-
  lib/acc/AccMixPow.lean — T46 shared library, P vs NP cell 5' (round 774). **One difference operator.** Over F_2,
  Dw 1 applied twice is Dw 2 (D1_D1), so Dw 2 = D1^2 and Dw 4 = D1^4 (Dw2_pow, Dw4_pow). Hence the reduced form of
  AccMixDiff is a single power: Red A B c g v = Dpow 1 (A + 2 B) g (v + c) (Red_pow). On functions of period 6,
  D1^8 = D1^2 (pow8), so Dpow 1 (N + 6) = Dpow 1 N for N >= 2 (pow_per). So the F_2 coefficients of a mixed-weight
  MOD_6 gate (weights 1, 2, 4, 5) depend only on N = #1 + #5 + 2 (#2 + #4) (mod 6 once N >= 2) and the offset.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixDiff
namespace LibAccMixPow
set_option autoImplicit false
open LibAccMixDiff (Dw Dpow Dw_congr Dpow_congr Dw_Dpow Per6 Dpow_per Red)

theorem Dpow_add (w : Nat) (f : Nat → Bool) : ∀ a b v, Dpow w (a + b) f v = Dpow w a (Dpow w b f) v
  | 0, b, v => by rw [Nat.zero_add]; rfl
  | a + 1, b, v => by
    rw [Nat.add_right_comm]
    show Dw w (Dpow w (a + b) f) v = Dw w (Dpow w a (Dpow w b f)) v
    exact Dw_congr w _ _ (fun u => Dpow_add w f a b u) v

theorem D1_D1 (f : Nat → Bool) (v : Nat) : Dw 1 (Dw 1 f) v = Dw 2 f v := by
  show xor (xor (f v) (f (v + 1))) (xor (f (v + 1)) (f (v + 1 + 1))) = xor (f v) (f (v + 2))
  cases f v <;> cases f (v + 1) <;> cases f (v + 2) <;> rfl

theorem Dw_double (w : Nat) (f : Nat → Bool) (v : Nat) : Dw w (Dw w f) v = Dw (w + w) f v := by
  show xor (xor (f v) (f (v + w))) (xor (f (v + w)) (f (v + w + w))) = xor (f v) (f (v + (w + w)))
  rw [Nat.add_assoc]
  cases f v <;> cases f (v + w) <;> cases f (v + (w + w)) <;> rfl

theorem Dw2_pow (f : Nat → Bool) (v : Nat) : Dw 2 f v = Dpow 1 2 f v := (D1_D1 f v).symm

theorem Dw4_pow (f : Nat → Bool) (v : Nat) : Dw 4 f v = Dpow 1 4 f v := by
  show Dw 4 f v = Dw 1 (Dw 1 (Dw 1 (Dw 1 f))) v
  rw [Dw_congr 1 _ (Dw 2 (Dw 1 f)) (fun u => D1_D1 (Dw 1 f) u)]
  have e : ∀ u, Dw 2 (Dw 1 f) u = Dw 1 (Dw 2 f) u := fun u => (LibAccMixDiff.Dw_comm 1 2 f u).symm
  rw [Dw_congr 1 _ _ e, D1_D1, Dw_double]

theorem Dpow2 : ∀ B (f : Nat → Bool) v, Dpow 2 B f v = Dpow 1 (2 * B) f v
  | 0, _, _ => rfl
  | B + 1, f, v => by
    show Dw 2 (Dpow 2 B f) v = Dw 1 (Dw 1 (Dpow 1 (2 * B) f)) v
    rw [Dw_congr 2 _ _ (fun u => Dpow2 B f u), D1_D1]

/-- **The reduced form is one power of D1.** -/
theorem Red_pow (A B c : Nat) (g : Nat → Bool) (v : Nat) : Red A B c g v = Dpow 1 (A + 2 * B) g (v + c) := by
  show Dpow 1 A (Dpow 2 B g) (v + c) = _
  rw [Dpow_add 1 g A (2 * B)]
  exact Dpow_congr 1 A _ _ (fun u => Dpow2 B g u) (v + c)

theorem Dw_per6 (w : Nat) (f : Nat → Bool) (hf : Per6 f) (v : Nat) : Dw (w + 6) f v = Dw w f v := by
  show xor (f v) (f (v + (w + 6))) = xor (f v) (f (v + w))
  rw [← Nat.add_assoc, hf]

theorem pow8 (f : Nat → Bool) (hf : Per6 f) (v : Nat) : Dpow 1 8 f v = Dpow 1 2 f v := by
  rw [Dpow_add 1 f 4 4 v, ← Dw4_pow, Dw_congr 4 _ _ (fun u => (Dw4_pow f u).symm), Dw_double, ← Dw2_pow]
  exact Dw_per6 2 f hf v

/-- **Period 6 in N from N = 2.** -/
theorem pow_per (f : Nat → Bool) (hf : Per6 f) (N : Nat) (v : Nat) : Dpow 1 (N + 2 + 6) f v = Dpow 1 (N + 2) f v := by
  have e1 : N + 2 + 6 = N + 8 := rfl
  rw [e1, Dpow_add 1 f N 8 v, Dpow_add 1 f N 2 v]
  exact Dpow_congr 1 N _ _ (fun u => pow8 f hf u) v

end LibAccMixPow

#print axioms LibAccMixPow.Dpow_add
#print axioms LibAccMixPow.D1_D1
#print axioms LibAccMixPow.Dw_double
#print axioms LibAccMixPow.Dw2_pow
#print axioms LibAccMixPow.Dw4_pow
#print axioms LibAccMixPow.Dpow2
#print axioms LibAccMixPow.Red_pow
#print axioms LibAccMixPow.Dw_per6
#print axioms LibAccMixPow.pow8
#print axioms LibAccMixPow.pow_per
