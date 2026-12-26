/-
  lib/acc/AccCoverB.lean — T46 shared library, P vs NP cell 5' (round 1140). A low-degree XOR of MOD_3 gates touches
  at most as many inputs as it has gates (cover_le_B). Proof by integer double counting: gate g gets weight
  cof n |S_g| = n!/|S_g| (mul_cof, no division), so the total incidence weight is n!·r (sum_swap, sum_cond,
  sum_const); a touched input j lies in a gate g0 of largest support among those containing j, every gate containing
  j has weight at least that of g0 (cof_anti), and there are at least |S_g0| such gates (LibAccDegGe.deg_ge), so j
  receives weight at least n! (sum_ge_cnt).
    fact, cof, mul_assoc', mul_cof, fact_pos, sumN, sum_congr, sum_le, sum_add, sum_swap, sum_cond, sum_const,
    sum_ge_cnt, cnt_le_n, cof_anti, cover_le_B
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDegGe
namespace LibAccCoverB
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (bself bne)
open LibAccFacetLow (LowD)
open LibAccMaxBound (cnt)
open LibAccDegGe (exB_any exB_any_t exists_max_q deg_ge)

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- Cofactor of s in n! (for 1 <= s <= n). -/
def cof : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, s => cond (Nat.beq s (k + 1)) (fact k) ((k + 1) * cof k s)

theorem mul_assoc' (a b : Nat) : ∀ c, a * (b * c) = a * b * c
  | 0 => rfl
  | c + 1 => by
    show a * (b * c + b) = a * b * c + a * b
    rw [Nat.left_distrib, mul_assoc' a b c]

theorem mul_cof : ∀ n s, 1 ≤ s → s ≤ n → s * cof n s = fact n
  | 0, s, h1, h2 => absurd (Nat.le_trans h1 h2) (Nat.not_succ_le_zero 0)
  | k + 1, s, h1, h2 => by
    show s * cond (Nat.beq s (k + 1)) (fact k) ((k + 1) * cof k s) = (k + 1) * fact k
    match Nat.eq_or_lt_of_le h2 with
    | .inl e => rw [e, bself]; rfl
    | .inr l =>
      rw [bne s (k + 1) (Nat.ne_of_lt l)]
      show s * ((k + 1) * cof k s) = (k + 1) * fact k
      rw [mul_assoc', Nat.mul_comm s (k + 1), ← mul_assoc', mul_cof k s h1 (Nat.le_of_lt_succ l)]

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.zero_lt_succ 0
  | k + 1 => Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (fact_pos k)

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumN f k + f k

theorem sum_congr (f h : Nat → Nat) : ∀ n, (∀ i, i < n → f i = h i) → sumN f n = sumN h n
  | 0, _ => rfl
  | k + 1, e => by
    show sumN f k + f k = sumN h k + h k
    rw [sum_congr f h k (fun i l => e i (Nat.lt_succ_of_lt l)), e k (Nat.lt_succ_self k)]

theorem sum_le (f h : Nat → Nat) : ∀ n, (∀ i, i < n → f i ≤ h i) → sumN f n ≤ sumN h n
  | 0, _ => Nat.le_refl 0
  | k + 1, e => Nat.add_le_add (sum_le f h k (fun i l => e i (Nat.lt_succ_of_lt l))) (e k (Nat.lt_succ_self k))

theorem sum_add (f h : Nat → Nat) : ∀ n, sumN (fun i => f i + h i) n = sumN f n + sumN h n
  | 0 => rfl
  | k + 1 => by
    show sumN (fun i => f i + h i) k + (f k + h k) = sumN f k + f k + (sumN h k + h k)
    rw [sum_add f h k, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (sumN h k) (f k) (h k),
      Nat.add_comm (sumN h k) (f k), Nat.add_assoc (f k) (sumN h k) (h k)]

theorem sum_swap (A : Nat → Nat → Nat) (r : Nat) : ∀ n,
    sumN (fun j => sumN (fun g => A j g) r) n = sumN (fun g => sumN (fun j => A j g) n) r
  | 0 => by
    show 0 = sumN (fun _ => 0) r
    exact (sum_zero r).symm
  | k + 1 => by
    show sumN (fun j => sumN (fun g => A j g) r) k + sumN (fun g => A k g) r
      = sumN (fun g => sumN (fun j => A j g) k + A k g) r
    rw [sum_add, sum_swap A r k]
where
  sum_zero : ∀ r, sumN (fun _ => 0) r = 0
    | 0 => rfl
    | r + 1 => by show sumN (fun _ => 0) r + 0 = 0; rw [sum_zero r]

theorem sum_cond (P : Nat → Bool) (c : Nat) : ∀ n, sumN (fun j => cond (P j) c 0) n = c * cnt P n
  | 0 => rfl
  | k + 1 => by
    show sumN (fun j => cond (P j) c 0) k + cond (P k) c 0 = c * (cnt P k + cond (P k) 1 0)
    rw [sum_cond P c k, Nat.left_distrib]
    cases P k
    · rfl
    · show c * cnt P k + c = c * cnt P k + c * 1
      rw [Nat.mul_one]

theorem sum_const (k : Nat) : ∀ r, sumN (fun _ => k) r = k * r
  | 0 => rfl
  | r + 1 => by show sumN (fun _ => k) r + k = k * (r + 1); rw [sum_const k r, Nat.mul_succ]

theorem sum_ge_cnt (q : Nat → Bool) (w : Nat → Nat) (m : Nat) : ∀ r, (∀ g, g < r → q g = true → m ≤ w g) →
    m * cnt q r ≤ sumN (fun g => cond (q g) (w g) 0) r
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    show m * (cnt q k + cond (q k) 1 0) ≤ sumN (fun g => cond (q g) (w g) 0) k + cond (q k) (w k) 0
    rw [Nat.left_distrib]
    refine Nat.add_le_add (sum_ge_cnt q w m k (fun g l p => h g (Nat.lt_succ_of_lt l) p)) ?_
    cases a : q k
    · exact Nat.le_refl _
    · show m * 1 ≤ w k
      rw [Nat.mul_one]; exact h k (Nat.lt_succ_self k) a

theorem cnt_le_n (P : Nat → Bool) : ∀ n, cnt P n ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    show cnt P k + cond (P k) 1 0 ≤ k + 1
    cases P k
    · exact Nat.le_succ_of_le (cnt_le_n P k)
    · exact Nat.succ_le_succ (cnt_le_n P k)

/-- **Cofactors decrease**: a <= b gives cof n b <= cof n a. -/
theorem cof_anti (n a b : Nat) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) : cof n b ≤ cof n a := by
  cases Nat.lt_or_ge (cof n a) (cof n b) with
  | inr h => exact h
  | inl h =>
    exfalso
    have e1 := mul_cof n a ha (Nat.le_trans hab hb)
    have e2 := mul_cof n b (Nat.le_trans ha hab) hb
    have s1 : b * (cof n a + 1) ≤ b * cof n b := Nat.mul_le_mul_left b h
    rw [Nat.mul_succ] at s1
    have s2 : a * cof n a + b ≤ b * cof n a + b := Nat.add_le_add_right (Nat.mul_le_mul_right (cof n a) hab) b
    have s3 := Nat.le_trans s2 s1
    rw [e1, e2] at s3
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.le_trans ha hab)) s3)

/-- **Covered inputs at most gates.** A degree-below-(T+1) XOR (T >= 3) of r non-constant MOD_3 gates on pairwise
  different supports below n, each of size at least T + 2, touches at most r inputs below n. -/
theorem cover_le_B (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (hT : 3 ≤ T)
    (hD : LowD n r (T + 1) S t) (hnc : ∀ g, g < r → nc (t g) = true)
    (hdist : ∀ g g', g < r → g' < r → g ≠ g' → (∀ i, i < n → S g i = S g' i) → False)
    (hfan : ∀ g, g < r → T + 2 ≤ cnt (S g) n) :
    cnt (fun j => exB_any (fun g => S g j) r) n ≤ r := by
  have hs1 : ∀ g, g < r → 1 ≤ cnt (S g) n := fun g hg => Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (T + 1))) (hfan g hg)
  have tot : sumN (fun g => sumN (fun j => cond (S g j) (cof n (cnt (S g) n)) 0) n) r = fact n * r := by
    refine Eq.trans (sum_congr _ (fun _ => fact n) r (fun g hg => ?_)) (sum_const (fact n) r)
    show sumN (fun j => cond (S g j) (cof n (cnt (S g) n)) 0) n = fact n
    rw [sum_cond, Nat.mul_comm, mul_cof n _ (hs1 g hg) (cnt_le_n _ n)]
  have per : ∀ j, j < n → cond (exB_any (fun g => S g j) r) (fact n) 0
      ≤ sumN (fun g => cond (S g j) (cof n (cnt (S g) n)) 0) r := fun j hj => by
    cases a : exB_any (fun g => S g j) r
    · exact Nat.zero_le _
    · obtain ⟨g1, l1, q1⟩ := exB_any_t _ r a
      obtain ⟨g0, l0, q0, m⟩ := exists_max_q (fun g => S g j) (fun g => cnt (S g) n) r g1 l1 q1
      have dg := deg_ge n r T S t j hj hT hD hnc hdist hfan g0 l0 q0
      have lo := sum_ge_cnt (fun g => S g j) (fun g => cof n (cnt (S g) n)) (cof n (cnt (S g0) n)) r
        (fun g hg p => cof_anti n _ _ (hs1 g hg) (m g hg p) (cnt_le_n _ n))
      refine Nat.le_trans ?_ lo
      show fact n ≤ cof n (cnt (S g0) n) * cnt (fun g => S g j) r
      rw [← mul_cof n _ (hs1 g0 l0) (cnt_le_n _ n), Nat.mul_comm]
      exact Nat.mul_le_mul_left _ dg
  have big := Nat.le_trans (sum_le _ _ n per) (Nat.le_of_eq (Eq.trans (sum_swap (fun j g => cond (S g j) (cof n (cnt (S g) n)) 0) r n) tot))
  rw [sum_cond] at big
  exact Nat.le_of_mul_le_mul_left big (fact_pos n)

end LibAccCoverB

#print axioms LibAccCoverB.mul_assoc'
#print axioms LibAccCoverB.mul_cof
#print axioms LibAccCoverB.fact_pos
#print axioms LibAccCoverB.sum_congr
#print axioms LibAccCoverB.sum_le
#print axioms LibAccCoverB.sum_add
#print axioms LibAccCoverB.sum_swap
#print axioms LibAccCoverB.sum_cond
#print axioms LibAccCoverB.sum_const
#print axioms LibAccCoverB.sum_ge_cnt
#print axioms LibAccCoverB.cnt_le_n
#print axioms LibAccCoverB.cof_anti
#print axioms LibAccCoverB.cover_le_B
