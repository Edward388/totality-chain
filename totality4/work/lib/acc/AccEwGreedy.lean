/-
  lib/acc/AccEwGreedy.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A4b: the greedy hitting set. For a
  finite family Cs of dense functions on ell bits, greedyH ell t Cs takes t best words (AccEwAvg.bestW) one after
  another, each time dropping the functions already hit.
    filtF, filt_hit       the functions not hit by w; |filtF w Cs| + hitW w Cs = |Cs|
    step_shrink           all dense ⇒ 4·|filtF (best) Cs| ≤ 3·|Cs|
    g_len, g_all          the t words have ell bits
    g_cover               each C of Cs is hit by the words or still in the remainder
    g_size                4^t·|remainder| ≤ 3^t·|Cs|
    greedy_hit            3^t·|Cs| < 4^t ⇒ the t words hit every C of Cs (a hitting set of size t, constructed)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwAvg

namespace LibAccEwGreedy
open LibAccEwSplit LibAccEwHit LibAccEwAvg

/-- the functions not hit by w. -/
def filtF (w : List Bool) : List (List Bool → Bool) → List (List Bool → Bool)
  | [] => []
  | C :: Cs => cond (C w) (filtF w Cs) (C :: filtF w Cs)

theorem filt_hit (w : List Bool) : ∀ Cs, (filtF w Cs).length + hitW w Cs = Cs.length
  | [] => rfl
  | C :: Cs => by
    show (cond (C w) (filtF w Cs) (C :: filtF w Cs)).length + (bv (C w) + hitW w Cs) = Cs.length + 1
    have ih := filt_hit w Cs
    cases C w with
    | true =>
      show (filtF w Cs).length + (1 + hitW w Cs) = Cs.length + 1
      rw [← ih]; lib_nat
    | false =>
      show (filtF w Cs).length + 1 + (0 + hitW w Cs) = Cs.length + 1
      rw [← ih]; lib_nat

theorem filt_dense (ell : Nat) (w : List Bool) : ∀ Cs, AllDense ell Cs → AllDense ell (filtF w Cs)
  | [], _ => trivial
  | C :: Cs, ⟨h, hs⟩ => by
    show AllDense ell (cond (C w) (filtF w Cs) (C :: filtF w Cs))
    cases C w with
    | true => exact filt_dense ell w Cs hs
    | false => exact ⟨h, filt_dense ell w Cs hs⟩

theorem le_of_add_r {a b : Nat} : ∀ c, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => le_of_add_r c (Nat.le_of_succ_le_succ h)

/-- the best word for a family. -/
def best (ell : Nat) (Cs : List (List Bool → Bool)) : List Bool := bestW (fun w => hitW w Cs) (cube ell)

/-- **One step keeps at most three quarters.** -/
theorem step_shrink (ell : Nat) (Cs : List (List Bool → Bool)) (h : AllDense ell Cs) :
    4 * (filtF (best ell Cs) Cs).length ≤ 3 * Cs.length := by
  have e := filt_hit (best ell Cs) Cs
  have a : Cs.length ≤ 4 * hitW (best ell Cs) Cs := (avg_hit ell Cs h).1
  generalize (filtF (best ell Cs) Cs).length = r at e ⊢
  generalize hitW (best ell Cs) Cs = x at e a
  rw [← e] at a ⊢
  refine le_of_add_r (r + x) ?_
  have : 4 * r + (r + x) ≤ 4 * r + 4 * x := Nat.add_le_add_left a _
  refine Nat.le_trans this (Nat.le_of_eq ?_)
  lib_nat

/-- the greedy words and the remainder. -/
def greedyH (ell : Nat) : Nat → List (List Bool → Bool) → List (List Bool) × List (List Bool → Bool)
  | 0, Cs => ([], Cs)
  | t + 1, Cs => (best ell Cs :: (greedyH ell t (filtF (best ell Cs) Cs)).1, (greedyH ell t (filtF (best ell Cs) Cs)).2)

theorem g_len (ell : Nat) : ∀ t Cs, (greedyH ell t Cs).1.length = t
  | 0, _ => rfl
  | t + 1, _ => congrArg (· + 1) (g_len ell t _)

theorem g_all (ell : Nat) : ∀ t Cs, AllLen ell (greedyH ell t Cs).1
  | 0, _ => trivial
  | t + 1, _ => ⟨best_len _ ell _ (all_cube ell) (cube_ne ell), g_all ell t _⟩

theorem mem_filt (w : List Bool) (C : List Bool → Bool) : ∀ Cs, MemL C Cs → C w = true ∨ MemL C (filtF w Cs)
  | [], h => nomatch h
  | D :: Ds, h => by
    show C w = true ∨ MemL C (cond (D w) (filtF w Ds) (D :: filtF w Ds))
    cases h with
    | inl e =>
      subst e
      cases hc : C w with
      | true => exact Or.inl rfl
      | false => exact Or.inr (Or.inl rfl)
    | inr hm =>
      cases mem_filt w C Ds hm with
      | inl ht => exact Or.inl ht
      | inr hf =>
        cases D w with
        | true => exact Or.inr hf
        | false => exact Or.inr (Or.inr hf)

theorem or_true_l' (a b : Bool) (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_true_r' (a b : Bool) (h : b = true) : (a || b) = true := by rw [h]; cases a <;> rfl

/-- **Every function is hit or remains.** -/
theorem g_cover (ell : Nat) (C : List Bool → Bool) : ∀ t Cs, MemL C Cs →
    anyB C (greedyH ell t Cs).1 = true ∨ MemL C (greedyH ell t Cs).2
  | 0, _, h => Or.inr h
  | t + 1, Cs, h => by
    show (C (best ell Cs) || anyB C (greedyH ell t (filtF (best ell Cs) Cs)).1) = true ∨
      MemL C (greedyH ell t (filtF (best ell Cs) Cs)).2
    cases mem_filt (best ell Cs) C Cs h with
    | inl ht => exact Or.inl (or_true_l' _ _ ht)
    | inr hf =>
      cases g_cover ell C t _ hf with
      | inl ha => exact Or.inl (or_true_r' _ _ ha)
      | inr hr => exact Or.inr hr

/-- **The remainder shrinks geometrically.** -/
theorem g_size (ell : Nat) : ∀ t Cs, AllDense ell Cs → 4 ^ t * (greedyH ell t Cs).2.length ≤ 3 ^ t * Cs.length
  | 0, Cs, _ => by
    show 1 * Cs.length ≤ 1 * Cs.length
    exact Nat.le_refl _
  | t + 1, Cs, h => by
    show 4 ^ t * 4 * (greedyH ell t (filtF (best ell Cs) Cs)).2.length ≤ 3 ^ t * 3 * Cs.length
    have ih := g_size ell t _ (filt_dense ell (best ell Cs) Cs h)
    have st := step_shrink ell Cs h
    generalize (greedyH ell t (filtF (best ell Cs) Cs)).2.length = R at ih
    generalize (filtF (best ell Cs) Cs).length = F at ih st
    have e1 : 4 ^ t * 4 * R = 4 * (4 ^ t * R) := by generalize 4 ^ t = A; lib_nat
    have e2 : 3 ^ t * 3 * Cs.length = 3 ^ t * (3 * Cs.length) := by generalize 3 ^ t = A; lib_nat
    rw [e1, e2]
    refine Nat.le_trans (Nat.mul_le_mul_left 4 ih) ?_
    have e3 : 4 * (3 ^ t * F) = 3 ^ t * (4 * F) := by generalize 3 ^ t = A; lib_nat
    rw [e3]
    exact Nat.mul_le_mul_left _ st

/-- **The greedy words form a hitting set once 3^t·|Cs| < 4^t.** -/
theorem greedy_hit (ell t : Nat) (Cs : List (List Bool → Bool)) (h : AllDense ell Cs) (ht : 3 ^ t * Cs.length < 4 ^ t)
    (C : List Bool → Bool) (hm : MemL C Cs) : anyB C (greedyH ell t Cs).1 = true := by
  cases g_cover ell C t Cs hm with
  | inl ha => exact ha
  | inr hr =>
    have hpos : 1 ≤ (greedyH ell t Cs).2.length := by
      generalize (greedyH ell t Cs).2 = R at hr
      cases R with
      | nil => exact absurd hr (fun h => nomatch h)
      | cons _ R => exact Nat.le_add_left 1 R.length
    have := g_size ell t Cs h
    exact absurd (Nat.lt_of_lt_of_le ht (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.le_trans (Nat.mul_le_mul_left _ hpos) this)))
      (Nat.lt_irrefl _)

end LibAccEwGreedy

#print axioms LibAccEwGreedy.filt_hit
#print axioms LibAccEwGreedy.filt_dense
#print axioms LibAccEwGreedy.le_of_add_r
#print axioms LibAccEwGreedy.step_shrink
#print axioms LibAccEwGreedy.g_len
#print axioms LibAccEwGreedy.g_all
#print axioms LibAccEwGreedy.mem_filt
#print axioms LibAccEwGreedy.or_true_l'
#print axioms LibAccEwGreedy.or_true_r'
#print axioms LibAccEwGreedy.g_cover
#print axioms LibAccEwGreedy.g_size
#print axioms LibAccEwGreedy.greedy_hit
