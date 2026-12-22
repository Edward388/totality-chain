/-
  lib/acc/AccFieldCost8.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 field-build count F8: the
  explicit tower count. Every field on the recursion path of degD F0 B n is at most as large as the top field and
  has exponent at most the top exponent; every step prime is at most n; so with S = |degD F0 B n|,
  E = its exponent and X = 2 + n·S + S·(E·(n + 2) + 2) + S·(S + 3),
      degCost F0 B n ≤ B·(X + 1)                                                            (degCost_top)
  — a polynomial in the size of the field being built (S ≥ the size of every intermediate field).
    deg_succ, child_le, pathOK, path_of, steps_of_path, degCost_top
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost7

namespace LibAccFieldCost8
open LibKumTower LibKumTowerList LibAccFieldStepD LibAccFieldTowerD LibAccFactorD LibMod LibAccFieldCost4
open LibAccFieldCost6 LibAccFieldCost7

section Path
variable {R : Type}

/-- the child index of the recursion. -/
def ch (n : Nat) : Nat := dv (lpk n + 2) n * (lpk n + 1)

theorem deg_succ (F0 : FFData R) (B n : Nat) (h2 : 2 ≤ n) :
    degD F0 (B + 1) n = stepD (degD F0 B (ch n)).2 (lpk n + 1) (Nat.le_add_left 1 _)
      (LibPrimeB.prime1_of_prime (prime_lpk n h2)) := by
  show (match Nat.decLe 2 n with
    | isFalse _ => (⟨R, F0⟩ : Σ T : Type, FFData T)
    | isTrue h2 => stepD (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) (Nat.le_add_left 1 _)
        (LibPrimeB.prime1_of_prime (prime_lpk n h2))) = _
  cases Nat.decLe 2 n with
  | isFalse h => exact absurd h2 h
  | isTrue _ => rfl

theorem child_le (n : Nat) : ch n ≤ n := by
  have s := spec (lpk n + 2) n
  have e : (lpk n + 2) * dv (lpk n + 2) n = dv (lpk n + 2) n * (lpk n + 1) + dv (lpk n + 2) n := by
    generalize lpk n = l; generalize dv (l + 2) n = d; lib_nat
  show dv (lpk n + 2) n * (lpk n + 1) ≤ n
  refine Nat.le_trans (Nat.le_add_right _ (dv (lpk n + 2) n)) ?_
  rw [← e]
  exact Nat.le_trans (Nat.le_add_right _ (md (lpk n + 2) n)) (Nat.le_of_eq s.symm)

theorem r1_le (n : Nat) (h2 : 2 ≤ n) : lpk n + 1 ≤ n := (lpk_dvd n h2).1

/-- the bounds hold along the recursion path. -/
def pathOK (F0 : FFData R) (S E N : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | B + 1, n => 2 ≤ n → pathOK F0 S E N B (ch n) ∧ sz (degD F0 B (ch n)).2 ≤ S ∧
      (degD F0 B (ch n)).2.e ≤ E ∧ lpk n + 1 ≤ N ∧ sz (degD F0 (B + 1) n).2 ≤ S

theorem path_of (F0 : FFData R) : ∀ B n S E N, sz (degD F0 B n).2 ≤ S → (degD F0 B n).2.e ≤ E → n ≤ N →
    pathOK F0 S E N B n
  | 0, _, _, _, _, _, _, _ => trivial
  | B + 1, n, S, E, N, hS, hE, hN => fun h2 => by
    have hd := deg_succ F0 B n h2
    have hS' : sz (degD F0 B (ch n)).2 ≤ S := by
      refine Nat.le_trans ?_ hS
      rw [hd]; exact step_sz_ge _ _ _ _
    have hE' : (degD F0 B (ch n)).2.e ≤ E := by
      refine Nat.le_trans ?_ hE
      rw [hd]; exact step_e_ge _ _ _ _
    exact ⟨path_of F0 B (ch n) S E N hS' hE' (Nat.le_trans (child_le n) hN), hS', hE',
      Nat.le_trans (r1_le n h2) hN, hS⟩

/-- the explicit step bound. -/
def Xb (S E N : Nat) : Nat := 2 + N * S + S * (E * (N + 2) + 2) + S * (S + 3)

theorem steps_of_path (F0 : FFData R) (S E N : Nat) : ∀ B n, pathOK F0 S E N B n → stepsOK F0 (Xb S E N) B n
  | 0, _, _ => trivial
  | B + 1, n, hp => fun h2 => by
    obtain ⟨hc, hS, hE, hN, hT⟩ := hp h2
    refine ⟨steps_of_path F0 S E N B (ch n) hc, ?_⟩
    have hb := stepCost_sz (degD F0 B (ch n)).2 (lpk n + 1) (Nat.le_add_left 1 _)
      (LibPrimeB.prime1_of_prime (prime_lpk n h2))
    rw [← deg_succ F0 B n h2] at hb
    refine Nat.le_trans hb ?_
    unfold Xb
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul hN hT) 2)
      (Nat.mul_le_mul hS (Nat.add_le_add_right (Nat.mul_le_mul hE (Nat.add_le_add_right hN 2)) 2)))
      (Nat.mul_le_mul hS (Nat.add_le_add_right hS 3))

/-- **The explicit tower count.** -/
theorem degCost_top (F0 : FFData R) (B n : Nat) :
    degCost F0 B n ≤ B * (Xb (sz (degD F0 B n).2) (degD F0 B n).2.e n + 1) :=
  degCost_path F0 _ B n (steps_of_path F0 _ _ _ B n
    (path_of F0 B n _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)))

end Path

end LibAccFieldCost8

#print axioms LibAccFieldCost8.deg_succ
#print axioms LibAccFieldCost8.child_le
#print axioms LibAccFieldCost8.r1_le
#print axioms LibAccFieldCost8.path_of
#print axioms LibAccFieldCost8.steps_of_path
#print axioms LibAccFieldCost8.degCost_top
