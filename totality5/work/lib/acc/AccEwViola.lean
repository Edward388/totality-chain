/-
  lib/acc/AccEwViola.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A4e: fooling low F_2-degree
  functions gives hitting sets, and the seed-length wall of the sum-of-small-bias construction (Viola, Comput.
  Complexity 18 (2009), Theorem 2: the sum of d independent ε-biased distributions fools F_2 polynomials of degree d
  with error 16·ε^(1/2^(d−1)); seed d·log n + O(d·2^d·log(1/ε)); A3EW_SURVEY 8). That theorem is written here as
  the target ViolaStmt, not assumed.
    FoolsLow ws ell d num den   the word list ws under-counts no degree-d function by more than num/den
    any_false_cnt               anyB f ws = false ⇒ cntT f ws = 0
    fool_hit                    FoolsLow with 2^d·num < den, ws nonempty, f of degree d true somewhere
                                ⇒ f is true somewhere on ws (via sz_f2)
    ViolaStmt                   the target statement (sum of d small-bias lists fools degree d)
    seed_wall                   ℓ ≤ 2^D, 1 ≤ D ⇒ ℓ ≤ D·2^D: once the degree D reaches log₂ ℓ the seed term D·2^D
                                is at least ℓ, so the hitting set has at least 2^ℓ words — no savings
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwSZ

namespace LibAccEwViola
open LibAccEwSplit LibAccEwHit LibAccEwAvg LibAccEwSZ

/-- one-sided fooling of degree-d functions with error num/den. -/
def FoolsLow (ws : List (List Bool)) (ell d num den : Nat) : Prop :=
  ∀ f : List Bool → Bool, DegB ell d f →
    cntT f (cube ell) * ws.length * den ≤ cntT f ws * 2 ^ ell * den + num * ws.length * 2 ^ ell

theorem any_false_cnt (f : List Bool → Bool) : ∀ ws : List (List Bool), anyB f ws = false → cntT f ws = 0
  | [], _ => rfl
  | w :: ws, h => by
    have h' : (f w || anyB f ws) = false := h
    cases hw : f w with
    | true => rw [hw] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hw] at h'
      show cntT f ws + (match f w with | true => 1 | false => 0) = 0
      rw [hw, any_false_cnt f ws h']
      rfl

/-- **Fooling degree d with error below 2^(−d) hits every nonzero degree-d function.** -/
theorem fool_hit (ws : List (List Bool)) (ell d num den : Nat) (hF : FoolsLow ws ell d num den)
    (hd : 2 ^ d * num < den) (hw : 1 ≤ ws.length) (f : List Bool → Bool) (hf : DegB ell d f)
    (ha : anyB f (cube ell) = true) : anyB f ws = true := by
  cases h : anyB f ws with
  | true => rfl
  | false =>
    have c0 := any_false_cnt f ws h
    have i := hF f hf
    rw [c0, Nat.zero_mul, Nat.zero_mul, Nat.zero_add] at i
    have sz := sz_f2 ell d f hf ha
    have p1 := LibAccSatParam.one_le_two_pow ell
    generalize cntT f (cube ell) = C at i sz
    generalize ws.length = W at i hw
    generalize 2 ^ ell = P at i sz p1
    have h1 : P * W * den ≤ 2 ^ d * (C * W * den) := by
      refine Nat.le_trans (Nat.mul_le_mul_right den (Nat.mul_le_mul_right W sz)) (Nat.le_of_eq ?_)
      generalize 2 ^ d = Q; lib_nat
    have h2 : 2 ^ d * (C * W * den) ≤ 2 ^ d * (num * W * P) := Nat.mul_le_mul_left _ i
    have h3 : (P * W) * den ≤ (P * W) * (2 ^ d * num) := by
      refine Nat.le_trans (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h1 h2)) (Nat.le_of_eq ?_)
      · lib_nat
      · generalize 2 ^ d = Q; lib_nat
    have hP : 1 ≤ P * W := Nat.le_trans (Nat.le_of_eq rfl : 1 ≤ 1 * 1) (Nat.mul_le_mul p1 hw)
    exact absurd (Nat.le_of_mul_le_mul_left h3 hP) (Nat.not_le_of_gt hd)

/-- the target statement of the sum-of-small-bias construction (Viola 2009, Theorem 2), with the
    error left as a parameter: d lists that fool degree 1 with error e1 sum to a list fooling degree d with error ed. -/
def ViolaStmt (ell d : Nat) (sumL : List (List (List Bool)) → List (List Bool)) (e1n e1d edn edd : Nat) : Prop :=
  ∀ Ys : List (List (List Bool)), Ys.length = d → (∀ Y, Y ∈ Ys → FoolsLow Y ell 1 e1n e1d) → FoolsLow (sumL Ys) ell d edn edd

/-- **The seed wall.** -/
theorem seed_wall (ell D : Nat) (h : ell ≤ 2 ^ D) (hD : 1 ≤ D) : ell ≤ D * 2 ^ D :=
  Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hD))

end LibAccEwViola

#print axioms LibAccEwViola.any_false_cnt
#print axioms LibAccEwViola.fool_hit
#print axioms LibAccEwViola.seed_wall
