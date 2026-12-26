/-
  lib/acc/AccW66Exp.lean — T46 shared library, P vs NP cell 5' (round 1416). **The large-gate loss exponent that
  would give wall W67.** Gates are split by fan-in at a threshold D: wL D G n are the wires of the gates with more
  than D wires, wS D G n the rest (wL_wS: they add up to wiresL). W66halfW (open, a definition) says that for some
  p, q with 2p < q, every circuit computing the second count bit with a top reading the number of gates on mod 6
  satisfies D^(2p) n^(2q) <= C (wL + D)^(2p) (D wS + n)^q for every D >= 1 (that is, n^(2q) <= C (wL/D + 1)^(2p) (D wS + n)^q without division) — the known W66 bound has this form with the
  large-gate factor (k+1)^6 instead (k = number of large gates). w66half_W67: W66halfW implies W67, by taking D = 1
  and splitting into the cases W + 1 >= n and W + 1 < n (arith). Lean 4 core only, hand proofs, no axioms.
-/
import lib.acc.AccW67Bridge
namespace LibAccW66Exp
set_option autoImplicit false
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccIndepGreedy (cnt rd)
open LibAccUnitPick (ups)
open LibAccW67Stmt (wiresL W67)
open LibAccW67CubeImp (pw_mono pw_mul)

/-- Fan-in of a gate on the inputs below n. -/
def fin (ws : List Nat) (n : Nat) : Nat := cnt (rd ws) (ups n)

/-- Wires of the gates with more than D wires. -/
def wL (D : Nat) : List (List Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (ws, _) :: G, n => cond (Nat.blt D (fin ws n)) (fin ws n) 0 + wL D G n

/-- Wires of the gates with at most D wires. -/
def wS (D : Nat) : List (List Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (ws, _) :: G, n => cond (Nat.blt D (fin ws n)) 0 (fin ws n) + wS D G n

theorem wL_wS (D : Nat) : ∀ (G : List (List Nat × Nat)) (n : Nat), wL D G n + wS D G n = wiresL G n
  | [], _ => rfl
  | (ws, c) :: G, n => by
    show cond (Nat.blt D (fin ws n)) (fin ws n) 0 + wL D G n + (cond (Nat.blt D (fin ws n)) 0 (fin ws n) + wS D G n)
      = fin ws n + wiresL G n
    rw [← wL_wS D G n]
    generalize fin ws n = f
    generalize wL D G n = a
    generalize wS D G n = b
    cases Nat.blt D f
    · show 0 + a + (f + b) = f + (a + b)
      lib_nat
    · show f + a + (0 + b) = f + (a + b)
      lib_nat

/-- **W66halfW (open):** the large-gate loss exponent is below one half. -/
def W66halfW : Prop := ∃ C p q : Nat, p + p < q ∧ ∀ (n D : Nat) (G : List (List Nat × Nat)) (psi : Nat → Bool),
  1 ≤ D → (∀ x : List Bool, x.length = n → psi (md 6 (cntGW G x)) = b2t (cntB x)) →
  D ^ (p + p) * n ^ (q + q) ≤ C * (wL D G n + D) ^ (p + p) * (D * wS D G n + n) ^ q

theorem pw_add (a m : Nat) : ∀ k, a ^ (m + k) = a ^ m * a ^ k
  | 0 => (Nat.mul_one _).symm
  | k + 1 => by
    show a ^ (m + k) * a = a ^ m * (a ^ k * a)
    rw [pw_add a m k]
    generalize a ^ m = u
    generalize a ^ k = v
    lib_nat

theorem one_pw : ∀ k, (1 : Nat) ^ k = 1
  | 0 => rfl
  | k + 1 => by
    show 1 ^ k * 1 = 1
    rw [one_pw k]

theorem pw_pos (X : Nat) (hX : 1 ≤ X) (d : Nat) : 1 ≤ X ^ d := by
  have h := pw_mono 1 X hX d
  rw [one_pw] at h
  exact h

theorem pw_exp (X : Nat) (hX : 1 ≤ X) (a d : Nat) : X ^ a ≤ X ^ (a + d) := by
  rw [pw_add]
  have h := Nat.mul_le_mul_left (X ^ a) (pw_pos X hX d)
  rw [Nat.mul_one] at h
  exact h

theorem mcancel (a b c : Nat) (hc : 1 ≤ c) (h : a * c ≤ b * c) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl hl =>
    have h1 : (b + 1) * c ≤ a * c := Nat.mul_le_mul_right c hl
    have h2 : b * c + c = (b + 1) * c := (Nat.succ_mul b c).symm
    have h3 : b * c + 1 ≤ b * c + c := Nat.add_le_add_left hc _
    exact absurd (Nat.le_trans h3 (Nat.le_trans (Nat.le_of_eq h2) (Nat.le_trans h1 h))) (Nat.not_succ_le_self _)
  | inr hr => exact hr

theorem arith (C p q n X : Nat) (hpq : p + p ≤ q) (hX : 1 ≤ X)
    (h : n ^ (q + q) ≤ C * X ^ (p + p) * (X + n) ^ q) :
    n ^ (q + q) ≤ (C * 2 ^ q * (C * 2 ^ q) + C * 2 ^ q) * X ^ (p + p + q) := by
  cases Nat.lt_or_ge X n with
  | inr hge =>
    have e1 : X + n ≤ 2 * X :=
      Nat.le_trans (Nat.add_le_add_left hge X) (Nat.le_of_eq (by show X + X = 2 * X; lib_nat))
    have e2 : (X + n) ^ q ≤ 2 ^ q * X ^ q := by
      rw [← pw_mul]
      exact pw_mono _ _ e1 q
    have e3 : n ^ (q + q) ≤ C * 2 ^ q * X ^ (p + p + q) := by
      refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ e2) (Nat.le_of_eq ?_))
      rw [pw_add X (p + p) q]
      generalize X ^ (p + p) = u
      generalize X ^ q = v
      generalize 2 ^ q = t
      lib_nat
    exact Nat.le_trans e3 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  | inl hlt =>
    have hn : 1 ≤ n := Nat.le_trans hX (Nat.le_of_lt hlt)
    have e1 : X + n ≤ 2 * n :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hlt) n) (Nat.le_of_eq (by show n + n = 2 * n; lib_nat))
    have e2 : (X + n) ^ q ≤ 2 ^ q * n ^ q := by
      rw [← pw_mul]
      exact pw_mono _ _ e1 q
    have e3 : n ^ q * n ^ q ≤ (C * 2 ^ q * X ^ (p + p)) * n ^ q := by
      rw [← pw_add]
      refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ e2) (Nat.le_of_eq ?_))
      generalize X ^ (p + p) = u
      generalize n ^ q = v
      generalize 2 ^ q = t
      lib_nat
    have e4 := mcancel _ _ _ (pw_pos n hn q) e3
    have e5 : n ^ (q + q) ≤ C * 2 ^ q * (C * 2 ^ q) * X ^ (p + p + (p + p)) := by
      rw [pw_add n q q, pw_add X (p + p) (p + p)]
      refine Nat.le_trans (Nat.mul_le_mul e4 e4) (Nat.le_of_eq ?_)
      generalize X ^ (p + p) = u
      generalize C * 2 ^ q = K
      lib_nat
    have e6 : X ^ (p + p + (p + p)) ≤ X ^ (p + p + q) := by
      obtain ⟨d, hd⟩ := Nat.le.dest hpq
      have e7 : p + p + q = p + p + (p + p) + d := by
        rw [← hd]
        lib_nat
      rw [e7]
      exact pw_exp X hX _ d
    exact Nat.le_trans e5 (Nat.le_trans (Nat.mul_le_mul_left _ e6) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

/-- **W66halfW implies W67.** -/
theorem w66half_W67 (h : W66halfW) : W67 := by
  obtain ⟨C, p, q, hpq, hb⟩ := h
  refine ⟨C * 2 ^ q * (C * 2 ^ q) + C * 2 ^ q, q + q, p + p + q, Nat.add_lt_add_right hpq q, ?_⟩
  intro n G psi hC
  have h0 := hb n 1 G psi (Nat.le_refl 1) hC
  rw [one_pw, Nat.one_mul] at h0
  have h1 := h0
  have eW := wL_wS 1 G n
  have hLw : wL 1 G n ≤ wiresL G n := by
    rw [← eW]
    exact Nat.le_add_right _ _
  have hSw : wS 1 G n ≤ wiresL G n := by
    rw [← eW]
    exact Nat.le_add_left _ _
  have hL : wL 1 G n + 1 ≤ wiresL G n + 1 := Nat.add_le_add_right hLw 1
  have hS : 1 * wS 1 G n + n ≤ wiresL G n + 1 + n := by
    rw [Nat.one_mul]
    exact Nat.add_le_add_right (Nat.le_trans hSw (Nat.le_add_right _ 1)) n
  have h2 : n ^ (q + q) ≤ C * (wiresL G n + 1) ^ (p + p) * (wiresL G n + 1 + n) ^ q :=
    Nat.le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left C (pw_mono _ _ hL _)) (pw_mono _ _ hS q))
  exact arith C p q n (wiresL G n + 1) (Nat.le_of_lt hpq) (Nat.le_add_left 1 _) h2

end LibAccW66Exp

#print axioms LibAccW66Exp.wL_wS
#print axioms LibAccW66Exp.pw_add
#print axioms LibAccW66Exp.one_pw
#print axioms LibAccW66Exp.pw_pos
#print axioms LibAccW66Exp.pw_exp
#print axioms LibAccW66Exp.mcancel
#print axioms LibAccW66Exp.arith
#print axioms LibAccW66Exp.w66half_W67
