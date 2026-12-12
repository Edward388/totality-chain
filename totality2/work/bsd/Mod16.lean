/-
  bsd/Mod16.lean — T39 cycle 21: residues mod 16 as a ring homomorphism ℕ → Z16, and the 2-adic
  congruences of the descent for the congruent numbers n = 2p, p ≡ 5 (mod 8).

  Lean 4 core. Tables generated mechanically; every law checked by case analysis and rfl.

    r16_add, r16_mul     r16 (a + b) = r16 a + r16 b, r16 (a b) = r16 a · r16 b
    fourth_odd           r16 (x⁴) = 1 for odd x, 0 for even x
    case_odd             M odd, p ≡ 5 (mod 8): M⁴ + 16e⁴ ≢ pN² (mod 16)
    case_reduced         e odd, p ≡ 5 (mod 8): M⁴ + e⁴ ≢ pN² (mod 16)
-/
namespace Mod16
inductive Z16 where
  | r0
  | r1
  | r2
  | r3
  | r4
  | r5
  | r6
  | r7
  | r8
  | r9
  | r10
  | r11
  | r12
  | r13
  | r14
  | r15
open Z16
def Z16.add : Z16 → Z16 → Z16
  | r0, r0 => r0
  | r0, r1 => r1
  | r0, r2 => r2
  | r0, r3 => r3
  | r0, r4 => r4
  | r0, r5 => r5
  | r0, r6 => r6
  | r0, r7 => r7
  | r0, r8 => r8
  | r0, r9 => r9
  | r0, r10 => r10
  | r0, r11 => r11
  | r0, r12 => r12
  | r0, r13 => r13
  | r0, r14 => r14
  | r0, r15 => r15
  | r1, r0 => r1
  | r1, r1 => r2
  | r1, r2 => r3
  | r1, r3 => r4
  | r1, r4 => r5
  | r1, r5 => r6
  | r1, r6 => r7
  | r1, r7 => r8
  | r1, r8 => r9
  | r1, r9 => r10
  | r1, r10 => r11
  | r1, r11 => r12
  | r1, r12 => r13
  | r1, r13 => r14
  | r1, r14 => r15
  | r1, r15 => r0
  | r2, r0 => r2
  | r2, r1 => r3
  | r2, r2 => r4
  | r2, r3 => r5
  | r2, r4 => r6
  | r2, r5 => r7
  | r2, r6 => r8
  | r2, r7 => r9
  | r2, r8 => r10
  | r2, r9 => r11
  | r2, r10 => r12
  | r2, r11 => r13
  | r2, r12 => r14
  | r2, r13 => r15
  | r2, r14 => r0
  | r2, r15 => r1
  | r3, r0 => r3
  | r3, r1 => r4
  | r3, r2 => r5
  | r3, r3 => r6
  | r3, r4 => r7
  | r3, r5 => r8
  | r3, r6 => r9
  | r3, r7 => r10
  | r3, r8 => r11
  | r3, r9 => r12
  | r3, r10 => r13
  | r3, r11 => r14
  | r3, r12 => r15
  | r3, r13 => r0
  | r3, r14 => r1
  | r3, r15 => r2
  | r4, r0 => r4
  | r4, r1 => r5
  | r4, r2 => r6
  | r4, r3 => r7
  | r4, r4 => r8
  | r4, r5 => r9
  | r4, r6 => r10
  | r4, r7 => r11
  | r4, r8 => r12
  | r4, r9 => r13
  | r4, r10 => r14
  | r4, r11 => r15
  | r4, r12 => r0
  | r4, r13 => r1
  | r4, r14 => r2
  | r4, r15 => r3
  | r5, r0 => r5
  | r5, r1 => r6
  | r5, r2 => r7
  | r5, r3 => r8
  | r5, r4 => r9
  | r5, r5 => r10
  | r5, r6 => r11
  | r5, r7 => r12
  | r5, r8 => r13
  | r5, r9 => r14
  | r5, r10 => r15
  | r5, r11 => r0
  | r5, r12 => r1
  | r5, r13 => r2
  | r5, r14 => r3
  | r5, r15 => r4
  | r6, r0 => r6
  | r6, r1 => r7
  | r6, r2 => r8
  | r6, r3 => r9
  | r6, r4 => r10
  | r6, r5 => r11
  | r6, r6 => r12
  | r6, r7 => r13
  | r6, r8 => r14
  | r6, r9 => r15
  | r6, r10 => r0
  | r6, r11 => r1
  | r6, r12 => r2
  | r6, r13 => r3
  | r6, r14 => r4
  | r6, r15 => r5
  | r7, r0 => r7
  | r7, r1 => r8
  | r7, r2 => r9
  | r7, r3 => r10
  | r7, r4 => r11
  | r7, r5 => r12
  | r7, r6 => r13
  | r7, r7 => r14
  | r7, r8 => r15
  | r7, r9 => r0
  | r7, r10 => r1
  | r7, r11 => r2
  | r7, r12 => r3
  | r7, r13 => r4
  | r7, r14 => r5
  | r7, r15 => r6
  | r8, r0 => r8
  | r8, r1 => r9
  | r8, r2 => r10
  | r8, r3 => r11
  | r8, r4 => r12
  | r8, r5 => r13
  | r8, r6 => r14
  | r8, r7 => r15
  | r8, r8 => r0
  | r8, r9 => r1
  | r8, r10 => r2
  | r8, r11 => r3
  | r8, r12 => r4
  | r8, r13 => r5
  | r8, r14 => r6
  | r8, r15 => r7
  | r9, r0 => r9
  | r9, r1 => r10
  | r9, r2 => r11
  | r9, r3 => r12
  | r9, r4 => r13
  | r9, r5 => r14
  | r9, r6 => r15
  | r9, r7 => r0
  | r9, r8 => r1
  | r9, r9 => r2
  | r9, r10 => r3
  | r9, r11 => r4
  | r9, r12 => r5
  | r9, r13 => r6
  | r9, r14 => r7
  | r9, r15 => r8
  | r10, r0 => r10
  | r10, r1 => r11
  | r10, r2 => r12
  | r10, r3 => r13
  | r10, r4 => r14
  | r10, r5 => r15
  | r10, r6 => r0
  | r10, r7 => r1
  | r10, r8 => r2
  | r10, r9 => r3
  | r10, r10 => r4
  | r10, r11 => r5
  | r10, r12 => r6
  | r10, r13 => r7
  | r10, r14 => r8
  | r10, r15 => r9
  | r11, r0 => r11
  | r11, r1 => r12
  | r11, r2 => r13
  | r11, r3 => r14
  | r11, r4 => r15
  | r11, r5 => r0
  | r11, r6 => r1
  | r11, r7 => r2
  | r11, r8 => r3
  | r11, r9 => r4
  | r11, r10 => r5
  | r11, r11 => r6
  | r11, r12 => r7
  | r11, r13 => r8
  | r11, r14 => r9
  | r11, r15 => r10
  | r12, r0 => r12
  | r12, r1 => r13
  | r12, r2 => r14
  | r12, r3 => r15
  | r12, r4 => r0
  | r12, r5 => r1
  | r12, r6 => r2
  | r12, r7 => r3
  | r12, r8 => r4
  | r12, r9 => r5
  | r12, r10 => r6
  | r12, r11 => r7
  | r12, r12 => r8
  | r12, r13 => r9
  | r12, r14 => r10
  | r12, r15 => r11
  | r13, r0 => r13
  | r13, r1 => r14
  | r13, r2 => r15
  | r13, r3 => r0
  | r13, r4 => r1
  | r13, r5 => r2
  | r13, r6 => r3
  | r13, r7 => r4
  | r13, r8 => r5
  | r13, r9 => r6
  | r13, r10 => r7
  | r13, r11 => r8
  | r13, r12 => r9
  | r13, r13 => r10
  | r13, r14 => r11
  | r13, r15 => r12
  | r14, r0 => r14
  | r14, r1 => r15
  | r14, r2 => r0
  | r14, r3 => r1
  | r14, r4 => r2
  | r14, r5 => r3
  | r14, r6 => r4
  | r14, r7 => r5
  | r14, r8 => r6
  | r14, r9 => r7
  | r14, r10 => r8
  | r14, r11 => r9
  | r14, r12 => r10
  | r14, r13 => r11
  | r14, r14 => r12
  | r14, r15 => r13
  | r15, r0 => r15
  | r15, r1 => r0
  | r15, r2 => r1
  | r15, r3 => r2
  | r15, r4 => r3
  | r15, r5 => r4
  | r15, r6 => r5
  | r15, r7 => r6
  | r15, r8 => r7
  | r15, r9 => r8
  | r15, r10 => r9
  | r15, r11 => r10
  | r15, r12 => r11
  | r15, r13 => r12
  | r15, r14 => r13
  | r15, r15 => r14
def Z16.mul : Z16 → Z16 → Z16
  | r0, r0 => r0
  | r0, r1 => r0
  | r0, r2 => r0
  | r0, r3 => r0
  | r0, r4 => r0
  | r0, r5 => r0
  | r0, r6 => r0
  | r0, r7 => r0
  | r0, r8 => r0
  | r0, r9 => r0
  | r0, r10 => r0
  | r0, r11 => r0
  | r0, r12 => r0
  | r0, r13 => r0
  | r0, r14 => r0
  | r0, r15 => r0
  | r1, r0 => r0
  | r1, r1 => r1
  | r1, r2 => r2
  | r1, r3 => r3
  | r1, r4 => r4
  | r1, r5 => r5
  | r1, r6 => r6
  | r1, r7 => r7
  | r1, r8 => r8
  | r1, r9 => r9
  | r1, r10 => r10
  | r1, r11 => r11
  | r1, r12 => r12
  | r1, r13 => r13
  | r1, r14 => r14
  | r1, r15 => r15
  | r2, r0 => r0
  | r2, r1 => r2
  | r2, r2 => r4
  | r2, r3 => r6
  | r2, r4 => r8
  | r2, r5 => r10
  | r2, r6 => r12
  | r2, r7 => r14
  | r2, r8 => r0
  | r2, r9 => r2
  | r2, r10 => r4
  | r2, r11 => r6
  | r2, r12 => r8
  | r2, r13 => r10
  | r2, r14 => r12
  | r2, r15 => r14
  | r3, r0 => r0
  | r3, r1 => r3
  | r3, r2 => r6
  | r3, r3 => r9
  | r3, r4 => r12
  | r3, r5 => r15
  | r3, r6 => r2
  | r3, r7 => r5
  | r3, r8 => r8
  | r3, r9 => r11
  | r3, r10 => r14
  | r3, r11 => r1
  | r3, r12 => r4
  | r3, r13 => r7
  | r3, r14 => r10
  | r3, r15 => r13
  | r4, r0 => r0
  | r4, r1 => r4
  | r4, r2 => r8
  | r4, r3 => r12
  | r4, r4 => r0
  | r4, r5 => r4
  | r4, r6 => r8
  | r4, r7 => r12
  | r4, r8 => r0
  | r4, r9 => r4
  | r4, r10 => r8
  | r4, r11 => r12
  | r4, r12 => r0
  | r4, r13 => r4
  | r4, r14 => r8
  | r4, r15 => r12
  | r5, r0 => r0
  | r5, r1 => r5
  | r5, r2 => r10
  | r5, r3 => r15
  | r5, r4 => r4
  | r5, r5 => r9
  | r5, r6 => r14
  | r5, r7 => r3
  | r5, r8 => r8
  | r5, r9 => r13
  | r5, r10 => r2
  | r5, r11 => r7
  | r5, r12 => r12
  | r5, r13 => r1
  | r5, r14 => r6
  | r5, r15 => r11
  | r6, r0 => r0
  | r6, r1 => r6
  | r6, r2 => r12
  | r6, r3 => r2
  | r6, r4 => r8
  | r6, r5 => r14
  | r6, r6 => r4
  | r6, r7 => r10
  | r6, r8 => r0
  | r6, r9 => r6
  | r6, r10 => r12
  | r6, r11 => r2
  | r6, r12 => r8
  | r6, r13 => r14
  | r6, r14 => r4
  | r6, r15 => r10
  | r7, r0 => r0
  | r7, r1 => r7
  | r7, r2 => r14
  | r7, r3 => r5
  | r7, r4 => r12
  | r7, r5 => r3
  | r7, r6 => r10
  | r7, r7 => r1
  | r7, r8 => r8
  | r7, r9 => r15
  | r7, r10 => r6
  | r7, r11 => r13
  | r7, r12 => r4
  | r7, r13 => r11
  | r7, r14 => r2
  | r7, r15 => r9
  | r8, r0 => r0
  | r8, r1 => r8
  | r8, r2 => r0
  | r8, r3 => r8
  | r8, r4 => r0
  | r8, r5 => r8
  | r8, r6 => r0
  | r8, r7 => r8
  | r8, r8 => r0
  | r8, r9 => r8
  | r8, r10 => r0
  | r8, r11 => r8
  | r8, r12 => r0
  | r8, r13 => r8
  | r8, r14 => r0
  | r8, r15 => r8
  | r9, r0 => r0
  | r9, r1 => r9
  | r9, r2 => r2
  | r9, r3 => r11
  | r9, r4 => r4
  | r9, r5 => r13
  | r9, r6 => r6
  | r9, r7 => r15
  | r9, r8 => r8
  | r9, r9 => r1
  | r9, r10 => r10
  | r9, r11 => r3
  | r9, r12 => r12
  | r9, r13 => r5
  | r9, r14 => r14
  | r9, r15 => r7
  | r10, r0 => r0
  | r10, r1 => r10
  | r10, r2 => r4
  | r10, r3 => r14
  | r10, r4 => r8
  | r10, r5 => r2
  | r10, r6 => r12
  | r10, r7 => r6
  | r10, r8 => r0
  | r10, r9 => r10
  | r10, r10 => r4
  | r10, r11 => r14
  | r10, r12 => r8
  | r10, r13 => r2
  | r10, r14 => r12
  | r10, r15 => r6
  | r11, r0 => r0
  | r11, r1 => r11
  | r11, r2 => r6
  | r11, r3 => r1
  | r11, r4 => r12
  | r11, r5 => r7
  | r11, r6 => r2
  | r11, r7 => r13
  | r11, r8 => r8
  | r11, r9 => r3
  | r11, r10 => r14
  | r11, r11 => r9
  | r11, r12 => r4
  | r11, r13 => r15
  | r11, r14 => r10
  | r11, r15 => r5
  | r12, r0 => r0
  | r12, r1 => r12
  | r12, r2 => r8
  | r12, r3 => r4
  | r12, r4 => r0
  | r12, r5 => r12
  | r12, r6 => r8
  | r12, r7 => r4
  | r12, r8 => r0
  | r12, r9 => r12
  | r12, r10 => r8
  | r12, r11 => r4
  | r12, r12 => r0
  | r12, r13 => r12
  | r12, r14 => r8
  | r12, r15 => r4
  | r13, r0 => r0
  | r13, r1 => r13
  | r13, r2 => r10
  | r13, r3 => r7
  | r13, r4 => r4
  | r13, r5 => r1
  | r13, r6 => r14
  | r13, r7 => r11
  | r13, r8 => r8
  | r13, r9 => r5
  | r13, r10 => r2
  | r13, r11 => r15
  | r13, r12 => r12
  | r13, r13 => r9
  | r13, r14 => r6
  | r13, r15 => r3
  | r14, r0 => r0
  | r14, r1 => r14
  | r14, r2 => r12
  | r14, r3 => r10
  | r14, r4 => r8
  | r14, r5 => r6
  | r14, r6 => r4
  | r14, r7 => r2
  | r14, r8 => r0
  | r14, r9 => r14
  | r14, r10 => r12
  | r14, r11 => r10
  | r14, r12 => r8
  | r14, r13 => r6
  | r14, r14 => r4
  | r14, r15 => r2
  | r15, r0 => r0
  | r15, r1 => r15
  | r15, r2 => r14
  | r15, r3 => r13
  | r15, r4 => r12
  | r15, r5 => r11
  | r15, r6 => r10
  | r15, r7 => r9
  | r15, r8 => r8
  | r15, r9 => r7
  | r15, r10 => r6
  | r15, r11 => r5
  | r15, r12 => r4
  | r15, r13 => r3
  | r15, r14 => r2
  | r15, r15 => r1

set_option maxHeartbeats 0 in
theorem Z16.add_assoc (a b c : Z16) : (a.add b).add c = a.add (b.add c) := by
  cases a <;> cases b <;> cases c <;> rfl

set_option maxHeartbeats 0 in
theorem Z16.distrib1 (a b : Z16) : a.mul (b.add r1) = (a.mul b).add a := by
  cases a <;> cases b <;> rfl

theorem Z16.add_zero (a : Z16) : a.add r0 = a := by cases a <;> rfl
theorem Z16.mul_zero (a : Z16) : a.mul r0 = r0 := by cases a <;> rfl

def r16 : Nat → Z16
  | 0 => r0
  | n + 1 => (r16 n).add r1

theorem r16_add (a : Nat) : ∀ b, r16 (a + b) = (r16 a).add (r16 b)
  | 0 => (Z16.add_zero _).symm
  | b + 1 => by
    show (r16 (a + b)).add r1 = (r16 a).add ((r16 b).add r1)
    rw [r16_add a b, Z16.add_assoc]

theorem r16_mul (a : Nat) : ∀ b, r16 (a * b) = (r16 a).mul (r16 b)
  | 0 => (Z16.mul_zero _).symm
  | b + 1 => by
    show r16 (a * b + a) = (r16 a).mul ((r16 b).add r1)
    rw [r16_add, r16_mul a b, Z16.distrib1]

def q4 (x : Nat) : Nat := x * x * (x * x)
def odd16 (z : Z16) : Bool := match z with
  | r0 => false
  | r1 => true
  | r2 => false
  | r3 => true
  | r4 => false
  | r5 => true
  | r6 => false
  | r7 => true
  | r8 => false
  | r9 => true
  | r10 => false
  | r11 => true
  | r12 => false
  | r13 => true
  | r14 => false
  | r15 => true

def p4 (z : Z16) : Z16 := (z.mul z).mul (z.mul z)

theorem r16_q4 (x : Nat) : r16 (q4 x) = p4 (r16 x) := by
  unfold q4 p4; rw [r16_mul, r16_mul]

/-- The table fact behind case_odd: for z odd, w any, u ∈ {5, 13}, v any:
    z⁴ + 16w⁴ (≡ z⁴) ≠ u·v². -/
theorem table_odd (z u v : Z16) (hz : odd16 z = true) (hu : u = r5 ∨ u = r13) :
    p4 z ≠ u.mul (v.mul v) := by
  cases hu with
  | inl h => subst h; cases z <;> cases v <;> first | exact Z16.noConfusion | exact (Bool.noConfusion hz) | (intro e; exact Z16.noConfusion e)
  | inr h => subst h; cases z <;> cases v <;> first | exact Z16.noConfusion | exact (Bool.noConfusion hz) | (intro e; exact Z16.noConfusion e)

theorem table_reduced (z w u v : Z16) (hw : odd16 w = true) (hu : u = r5 ∨ u = r13) :
    (p4 z).add (p4 w) ≠ u.mul (v.mul v) := by
  cases hu with
  | inl h => subst h; cases w <;> first | exact (Bool.noConfusion hw) | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))
  | inr h => subst h; cases w <;> first | exact (Bool.noConfusion hw) | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))

/-- M odd: M⁴ + 16e⁴ ≠ pN² (as natural numbers) when p ≡ 5 (mod 8). -/
theorem case_odd (M e N p : Nat) (hM : odd16 (r16 M) = true) (hp : r16 p = r5 ∨ r16 p = r13) :
    q4 M + 16 * q4 e ≠ p * (N * N) := by
  intro h
  have k := congrArg r16 h
  rw [r16_add, r16_mul 16, r16_mul p, r16_mul N, r16_q4] at k
  have z : (r16 16).mul (r16 (q4 e)) = r0 := by
    show r0.mul _ = r0
    cases r16 (q4 e) <;> rfl
  rw [z, Z16.add_zero] at k
  exact table_odd _ _ _ hM hp k

/-- e odd: M⁴ + e⁴ ≠ pN² when p ≡ 5 (mod 8). -/
theorem case_reduced (M e N p : Nat) (he : odd16 (r16 e) = true) (hp : r16 p = r5 ∨ r16 p = r13) :
    q4 M + q4 e ≠ p * (N * N) := by
  intro h
  have k := congrArg r16 h
  rw [r16_add, r16_mul p, r16_mul N, r16_q4, r16_q4] at k
  exact table_reduced _ _ _ _ he hp k

end Mod16

#print axioms Mod16.Z16.add_assoc
#print axioms Mod16.Z16.distrib1
#print axioms Mod16.Z16.add_zero
#print axioms Mod16.Z16.mul_zero
#print axioms Mod16.r16_add
#print axioms Mod16.r16_mul
#print axioms Mod16.r16_q4
#print axioms Mod16.table_odd
#print axioms Mod16.table_reduced
#print axioms Mod16.case_odd
#print axioms Mod16.case_reduced
