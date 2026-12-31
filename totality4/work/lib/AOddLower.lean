/-
  lib/AOddLower.lean — T46 shared library (size lower bound for odd perfect numbers from Euler's form):
    pr, fs, lastV      pr L = Π (P+1);  fs L = (Π of all but the last (P+1))² · (last P + 1)
    fs_last            fs L · lastV L = pr L · pr L   (L nonempty)
    even_lb            all exponents even and ≥ 1  ⇒  pr L · pr L ≤ n
    euler_lb           Euler form (one special entry), exponents ≥ 1, increasing primes  ⇒  fs L ≤ n
    six_lb             six or more increasing odd primes in Euler form  ⇒  15015² · 17 ≤ n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega4
import lib.AOmega4Box

namespace LibAOddLower
open LibAOddPerfectList LibAOddEuler LibANoSets LibAOddPerfectNo3

def pr : List (Nat × Nat) → Nat
  | [] => 1
  | y :: L => (y.1 + 1) * pr L

def fs : List (Nat × Nat) → Nat
  | [] => 1
  | [y] => y.1 + 1
  | y :: z :: L => (y.1 + 1) * (y.1 + 1) * fs (z :: L)

def lastV : List (Nat × Nat) → Nat
  | [] => 1
  | [y] => y.1 + 1
  | _ :: z :: L => lastV (z :: L)

theorem fs_last (y : Nat × Nat) : ∀ L : List (Nat × Nat), fs (y :: L) * lastV (y :: L) = pr (y :: L) * pr (y :: L)
  | [] => by show (y.1 + 1) * (y.1 + 1) = (y.1 + 1) * 1 * ((y.1 + 1) * 1); lib_nat
  | z :: L => by
    have ih := fs_last z L
    show (y.1 + 1) * (y.1 + 1) * fs (z :: L) * lastV (z :: L) = (y.1 + 1) * pr (z :: L) * ((y.1 + 1) * pr (z :: L))
    have e : (y.1 + 1) * (y.1 + 1) * fs (z :: L) * lastV (z :: L) = (y.1 + 1) * (y.1 + 1) * (fs (z :: L) * lastV (z :: L)) := by
      generalize fs (z :: L) = a; generalize lastV (z :: L) = b; lib_nat
    rw [e, ih]
    generalize pr (z :: L) = c; lib_nat

theorem le_pow_of_pos (a e : Nat) (he : 1 ≤ e) : a + 1 ≤ (a + 1) ^ e := by
  have h := Nat.pow_le_pow_right (Nat.succ_pos a) he
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul (a + 1)).symm) h

theorem sq_le_pow (a e : Nat) (he : 2 ≤ e) : (a + 1) * (a + 1) ≤ (a + 1) ^ e := by
  have h := Nat.pow_le_pow_right (Nat.succ_pos a) he
  exact Nat.le_trans (Nat.le_of_eq (congrArg (· * (a + 1)) (Nat.one_mul (a + 1)).symm)) h

theorem two_le_even {y : Nat × Nat} (he : evenE y) (hp : 1 ≤ y.2) : 2 ≤ y.2 := by
  obtain ⟨j, hj⟩ := he
  cases j with
  | zero => rw [hj] at hp; exact absurd hp (by decide)
  | succ j => rw [hj]; exact Nat.mul_le_mul_left 2 (Nat.succ_pos j)

theorem one_le_special {y : Nat × Nat} (hs : special y) : 1 ≤ y.2 := by
  obtain ⟨t, ht⟩ := hs.2
  rw [ht]; exact Nat.succ_pos _

theorem even_lb : ∀ L : List (Nat × Nat), allL evenE L → posE L → pr L * pr L ≤ nval L
  | [], _, _ => Nat.le_refl 1
  | y :: L, he, hp => by
    have ih := even_lb L he.2 hp.2
    have hy := sq_le_pow y.1 y.2 (two_le_even he.1 hp.1)
    show (y.1 + 1) * pr L * ((y.1 + 1) * pr L) ≤ (y.1 + 1) ^ y.2 * nval L
    have e : (y.1 + 1) * pr L * ((y.1 + 1) * pr L) = (y.1 + 1) * (y.1 + 1) * (pr L * pr L) := by
      generalize pr L = c; lib_nat
    rw [e]; exact Nat.mul_le_mul hy ih

theorem lastV_ge : ∀ (z : Nat × Nat) (L : List (Nat × Nat)), chainP (z :: L) → z.1 + 1 ≤ lastV (z :: L)
  | _, [], _ => Nat.le_refl _
  | z, w :: L, hc => Nat.le_trans (Nat.le_of_lt (Nat.succ_lt_succ hc.1)) (lastV_ge w L hc.2)

theorem one_le_fs : ∀ (z : Nat × Nat) (L : List (Nat × Nat)), 1 ≤ fs (z :: L)
  | z, [] => Nat.succ_pos z.1
  | z, w :: L => Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos z.1) (Nat.succ_pos z.1)) (one_le_fs w L)

/-- **Euler form ⇒ n ≥ (Π of all but the last (P+1))² · (last P + 1).** -/
theorem euler_lb : ∀ L : List (Nat × Nat), eulerP L → posE L → chainP L → fs L ≤ nval L
  | [], h, _, _ => h.elim
  | [y], h, _, _ => by
    cases h with
    | inl hs =>
      show y.1 + 1 ≤ (y.1 + 1) ^ y.2 * 1
      exact Nat.le_trans (le_pow_of_pos y.1 y.2 (one_le_special hs.1)) (Nat.le_of_eq (Nat.mul_one _).symm)
    | inr he => exact he.2.elim
  | y :: z :: L, h, hp, hc => by
    show (y.1 + 1) * (y.1 + 1) * fs (z :: L) ≤ (y.1 + 1) ^ y.2 * nval (z :: L)
    cases h with
    | inl hs =>
      have h1 := le_pow_of_pos y.1 y.2 (one_le_special hs.1)
      have h2 := even_lb (z :: L) hs.2 hp.2
      have h3 := fs_last z L
      have h4 : y.1 + 1 ≤ lastV (z :: L) := Nat.le_trans (Nat.le_of_lt (Nat.succ_lt_succ hc.1)) (lastV_ge z L hc.2)
      have e : (y.1 + 1) * (y.1 + 1) * fs (z :: L) = (y.1 + 1) * (fs (z :: L) * (y.1 + 1)) := by
        generalize fs (z :: L) = a; lib_nat
      rw [e]
      refine Nat.mul_le_mul h1 (Nat.le_trans (Nat.mul_le_mul_left _ h4) ?_)
      rw [h3]; exact h2
    | inr he =>
      have h1 := sq_le_pow y.1 y.2 (two_le_even he.1 hp.1)
      exact Nat.mul_le_mul h1 (euler_lb (z :: L) he.2 hp.2 hc.2)

/-! ### Six or more increasing odd primes -/

theorem even_step {P c k : Nat} (hc : P = 2 * c) (h : 2 * k < P) : 2 * k + 2 ≤ P := by
  rw [hc] at h ⊢
  cases Nat.lt_or_ge k c with
  | inl l => exact Nat.mul_le_mul_left 2 l
  | inr g => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 2 g)) (Nat.lt_irrefl _)

theorem not_prime9 (h : LibPrimePow.Prime 9) : False := by
  cases h.2 3 ⟨3, rfl⟩ with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)

theorem not_prime15 (h : LibPrimePow.Prime 15) : False := by
  cases h.2 3 ⟨5, rfl⟩ with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)

/-- Skipping a composite: `P` even, `P > 2k`, `2k + 3` composite, `P + 1` prime ⇒ `P ≥ 2k + 4`. -/
theorem skip {P c k : Nat} (hc : P = 2 * c) (h : 2 * k < P) (hp : LibPrimePow.Prime (P + 1))
    (hn : LibPrimePow.Prime (2 * k + 2 + 1) → False) : 2 * k + 4 ≤ P := by
  have h2 := even_step hc h
  cases Nat.eq_or_lt_of_le h2 with
  | inl e => rw [← e] at hp; exact (hn hp).elim
  | inr l => exact even_step (k := k + 1) hc l

theorem fs_ge_head (z : Nat × Nat) (L : List (Nat × Nat)) : z.1 + 1 ≤ fs (z :: L) := by
  cases L with
  | nil => exact Nat.le_refl _
  | cons w L =>
    show z.1 + 1 ≤ (z.1 + 1) * (z.1 + 1) * fs (w :: L)
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.succ_pos z.1)))
        (one_le_fs w L))

/-- **An odd perfect-shaped number with six or more increasing odd primes in Euler form is at least 15015² · 17.** -/
theorem six_lb (x1 x2 x3 x4 x5 x6 : Nat × Nat) (L : List (Nat × Nat))
    (hp : primesP (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: L)) (hc : chainP (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: L))
    (ho : oddsP (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: L)) (hpos : posE (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: L))
    (he : eulerP (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: L)) :
    15015 * 15015 * 17 ≤ nval (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: L) := by
  have h1 : 2 ≤ x1.1 := LibAOmega4Box.two_le_odd hp.1 ho.1
  obtain ⟨c2, e2⟩ := ho.2.1
  obtain ⟨c3, e3⟩ := ho.2.2.1
  obtain ⟨c4, e4⟩ := ho.2.2.2.1
  obtain ⟨c5, e5⟩ := ho.2.2.2.2.1
  obtain ⟨c6, e6⟩ := ho.2.2.2.2.2.1
  have h2 : 4 ≤ x2.1 := even_step (k := 1) e2 (Nat.lt_of_le_of_lt h1 hc.1)
  have h3 : 6 ≤ x3.1 := even_step (k := 2) e3 (Nat.lt_of_le_of_lt h2 hc.2.1)
  have h4 : 10 ≤ x4.1 := skip (k := 3) e4 (Nat.lt_of_le_of_lt h3 hc.2.2.1) hp.2.2.2.1 not_prime9
  have h5 : 12 ≤ x5.1 := even_step (k := 5) e5 (Nat.lt_of_le_of_lt h4 hc.2.2.2.1)
  have h6 : 16 ≤ x6.1 := skip (k := 6) e6 (Nat.lt_of_le_of_lt h5 hc.2.2.2.2.1) hp.2.2.2.2.2.1 not_prime15
  refine Nat.le_trans ?_ (euler_lb _ he hpos hc)
  show 15015 * 15015 * 17 ≤ (x1.1 + 1) * (x1.1 + 1) * ((x2.1 + 1) * (x2.1 + 1) * ((x3.1 + 1) * (x3.1 + 1) *
    ((x4.1 + 1) * (x4.1 + 1) * ((x5.1 + 1) * (x5.1 + 1) * fs (x6 :: L)))))
  have g6 : 17 ≤ fs (x6 :: L) := Nat.le_trans (Nat.succ_le_succ h6) (fs_ge_head x6 L)
  have s1 := Nat.succ_le_succ h1
  have s2 := Nat.succ_le_succ h2
  have s3 := Nat.succ_le_succ h3
  have s4 := Nat.succ_le_succ h4
  have s5 := Nat.succ_le_succ h5
  refine Nat.le_trans (Nat.le_of_eq (by decide : 15015 * 15015 * 17 = 3 * 3 * (5 * 5 * (7 * 7 * (11 * 11 * (13 * 13 * 17)))))) ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul s1 s1) (Nat.mul_le_mul (Nat.mul_le_mul s2 s2) (Nat.mul_le_mul (Nat.mul_le_mul s3 s3)
    (Nat.mul_le_mul (Nat.mul_le_mul s4 s4) (Nat.mul_le_mul (Nat.mul_le_mul s5 s5) g6))))

end LibAOddLower

#print axioms LibAOddLower.fs_last
#print axioms LibAOddLower.even_lb
#print axioms LibAOddLower.euler_lb
#print axioms LibAOddLower.six_lb

#print axioms LibAOddLower.le_pow_of_pos
#print axioms LibAOddLower.sq_le_pow
#print axioms LibAOddLower.two_le_even
#print axioms LibAOddLower.one_le_special
#print axioms LibAOddLower.lastV_ge
#print axioms LibAOddLower.one_le_fs
#print axioms LibAOddLower.even_step
#print axioms LibAOddLower.not_prime9
#print axioms LibAOddLower.not_prime15
#print axioms LibAOddLower.skip
#print axioms LibAOddLower.fs_ge_head
