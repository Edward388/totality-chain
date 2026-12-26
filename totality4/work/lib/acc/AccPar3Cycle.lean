/-
  lib/acc/AccPar3Cycle.lean — T46 shared library, P vs NP cell 5' (round 628). Parities of binomial sums over residue
  classes mod 3: v M = (sum_{k = a mod 3} C(M, k) mod 2)_{a = 0,1,2}, given here by its recursion
  v (M + 1)_a = v M_a xor v M_(a - 1) from v 0 = (1, 0, 0). For M >= 1 it cycles with period 3 through (1,1,0),
  (1,0,1), (0,1,1) (v_cyc), and for M >= 2 every non-constant residue set A (a 0/1 vector over Z_3 that is not
  constant) has odd inner product with v M or with v (M - 1) (v_hit). This is the counting core of the degree
  argument: b2 xor a non-constant period-3 symmetric function has degree >= m - 1 on m inputs.
    v, dot, v_cyc, hit_pair, three_cases, v_hit
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccPar3Cycle
set_option autoImplicit false

/-- Parity vector of the binomial sums of M over the residue classes mod 3. -/
def v : Nat → Bool × Bool × Bool
  | 0 => (true, false, false)
  | M + 1 => (xor (v M).1 (v M).2.2, xor (v M).2.1 (v M).1, xor (v M).2.2 (v M).2.1)

/-- Inner product over F_2. -/
def dot (A w : Bool × Bool × Bool) : Bool := xor (xor (A.1 && w.1) (A.2.1 && w.2.1)) (A.2.2 && w.2.2)

theorem v_cyc : ∀ j, v (3 * j + 1) = (true, true, false) ∧ v (3 * j + 2) = (true, false, true) ∧
    v (3 * j + 3) = (false, true, true)
  | 0 => ⟨rfl, rfl, rfl⟩
  | j + 1 => by
    obtain ⟨_, _, h3⟩ := v_cyc j
    have e1 : v (3 * (j + 1) + 1) = (true, true, false) := by
      show v (3 * j + 3 + 1) = _
      show (xor (v (3 * j + 3)).1 (v (3 * j + 3)).2.2, xor (v (3 * j + 3)).2.1 (v (3 * j + 3)).1,
        xor (v (3 * j + 3)).2.2 (v (3 * j + 3)).2.1) = _
      rw [h3]; rfl
    have e2 : v (3 * (j + 1) + 2) = (true, false, true) := by
      show (xor (v (3 * (j + 1) + 1)).1 (v (3 * (j + 1) + 1)).2.2, xor (v (3 * (j + 1) + 1)).2.1 (v (3 * (j + 1) + 1)).1,
        xor (v (3 * (j + 1) + 1)).2.2 (v (3 * (j + 1) + 1)).2.1) = _
      rw [e1]; rfl
    have e3 : v (3 * (j + 1) + 3) = (false, true, true) := by
      show (xor (v (3 * (j + 1) + 2)).1 (v (3 * (j + 1) + 2)).2.2, xor (v (3 * (j + 1) + 2)).2.1 (v (3 * (j + 1) + 2)).1,
        xor (v (3 * (j + 1) + 2)).2.2 (v (3 * (j + 1) + 2)).2.1) = _
      rw [e2]; rfl
    exact ⟨e1, e2, e3⟩

theorem hit_pair (A : Bool × Bool × Bool) (hA : ¬ (A.1 = A.2.1 ∧ A.2.1 = A.2.2)) (w w' : Bool × Bool × Bool)
    (hw : (w = (true, true, false) ∧ w' = (false, true, true)) ∨ (w = (true, false, true) ∧ w' = (true, true, false)) ∨
      (w = (false, true, true) ∧ w' = (true, false, true))) :
    dot A w = true ∨ dot A w' = true := by
  obtain ⟨a, b, c⟩ := A
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
    cases a <;> cases b <;> cases c <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd ⟨rfl, rfl⟩ hA

theorem three_cases : ∀ d, ∃ j, d + 2 = 3 * j + 2 ∨ d + 2 = 3 * j + 3 ∨ d + 2 = 3 * j + 4
  | 0 => ⟨0, Or.inl rfl⟩
  | d + 1 => by
    obtain ⟨j, h | h | h⟩ := three_cases d
    · exact ⟨j, Or.inr (Or.inl (by show d + 2 + 1 = _; rw [h]))⟩
    · exact ⟨j, Or.inr (Or.inr (by show d + 2 + 1 = _; rw [h]))⟩
    · exact ⟨j + 1, Or.inl (by show d + 2 + 1 = _; rw [h]; rfl)⟩

/-- **Every non-constant residue set is hit by v M or v (M - 1)**, for M >= 2. -/
theorem v_hit (A : Bool × Bool × Bool) (hA : ¬ (A.1 = A.2.1 ∧ A.2.1 = A.2.2)) (M : Nat) (hM : 2 ≤ M) :
    dot A (v M) = true ∨ dot A (v (M - 1)) = true := by
  obtain ⟨d, hd⟩ := Nat.le.dest hM
  subst hd
  rw [Nat.add_comm 2 d]
  obtain ⟨j, h | h | h⟩ := three_cases d
  · rw [h]
    show dot A (v (3 * j + 2)) = true ∨ dot A (v (3 * j + 1)) = true
    exact hit_pair A hA _ _ (Or.inr (Or.inl ⟨(v_cyc j).2.1, (v_cyc j).1⟩))
  · rw [h]
    show dot A (v (3 * j + 3)) = true ∨ dot A (v (3 * j + 2)) = true
    exact hit_pair A hA _ _ (Or.inr (Or.inr ⟨(v_cyc j).2.2, (v_cyc j).2.1⟩))
  · rw [h]
    show dot A (v (3 * (j + 1) + 1)) = true ∨ dot A (v (3 * j + 3)) = true
    exact hit_pair A hA _ _ (Or.inl ⟨(v_cyc (j + 1)).1, (v_cyc j).2.2⟩)

end LibAccPar3Cycle

#print axioms LibAccPar3Cycle.v
#print axioms LibAccPar3Cycle.dot
#print axioms LibAccPar3Cycle.v_cyc
#print axioms LibAccPar3Cycle.hit_pair
#print axioms LibAccPar3Cycle.three_cases
#print axioms LibAccPar3Cycle.v_hit
