/-
  lib/acc/AccGoodSeed.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): a good seed for a whole
  layer exists. If every one of the G gates of a layer fails on at most a p^(-t) share of the seed tuples and G < p^t,
  the union bound (AccUnion.union_rounds) leaves fewer bad tuples than tuples, so some tuple of t vectors in [0,p)^n
  is good for every gate at once (found by a finite search over the counts, no choice).
    sumN_lt          sumN n f < sumN n g  ⇒  some i < n with f i < g i
    cntV_lt, cntT_lt the same for counts over vectors and tuples, with the witness in range (VecB, TupB)
    cntT_one         #tuples = p^(n t)
    good_seed        AllRare Bs, |Bs| < p^t, 0 < p  ⇒  ∃ s, TupB p n t s ∧ anyI Bs s = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnion

namespace LibAccGoodSeed
open LibAccRSCount LibAccRSRounds LibAccUnion

theorem lt_irr {a : Nat} (h : a < a) : False := Nat.lt_irrefl a h

theorem sumN_lt (f g : Nat → Nat) : ∀ n, sumN n f < sumN n g → ∃ i, i < n ∧ f i < g i
  | 0, h => (lt_irr h).elim
  | n + 1, h => by
    match Nat.lt_or_ge (f n) (g n) with
    | Or.inl h1 => exact ⟨n, Nat.lt_succ_self n, h1⟩
    | Or.inr h1 =>
      match Nat.lt_or_ge (sumN n f) (sumN n g) with
      | Or.inl h2 =>
        match sumN_lt f g n h2 with
        | ⟨i, hi, hf⟩ => exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), hf⟩
      | Or.inr h2 =>
        have h3 : sumN n g + g n ≤ sumN n f + f n := Nat.add_le_add h2 h1
        exact (lt_irr (Nat.lt_of_lt_of_le h h3)).elim

/-- a vector of length n with entries in [0,p). -/
def VecB (p : Nat) : Nat → List Nat → Prop
  | 0, as => as = []
  | n + 1, l => match l with
    | [] => False
    | a :: as => a < p ∧ VecB p n as

/-- a tuple of t such vectors. -/
def TupB (p n : Nat) : Nat → List (List Nat) → Prop
  | 0, as => as = []
  | t + 1, l => match l with
    | [] => False
    | a :: as => VecB p n a ∧ TupB p n t as

theorem cntV_lt (p : Nat) : ∀ n (P Q : List Nat → Nat), cntV p n P < cntV p n Q → ∃ a, VecB p n a ∧ P a < Q a
  | 0, _, _, h => ⟨[], rfl, h⟩
  | n + 1, _, _, h =>
    match sumN_lt _ _ p h with
    | ⟨i, hi, h1⟩ =>
      match cntV_lt p n _ _ h1 with
      | ⟨as, ha, h2⟩ => ⟨i :: as, ⟨hi, ha⟩, h2⟩

theorem cntT_lt (p n : Nat) : ∀ t (P Q : List (List Nat) → Nat), cntT p n t P < cntT p n t Q →
    ∃ s, TupB p n t s ∧ P s < Q s
  | 0, _, _, h => ⟨[], rfl, h⟩
  | t + 1, _, _, h =>
    match cntV_lt p n _ _ h with
    | ⟨a, ha, h1⟩ =>
      match cntT_lt p n t _ _ h1 with
      | ⟨as, hs, h2⟩ => ⟨a :: as, ⟨ha, hs⟩, h2⟩

theorem cntT_one (p n : Nat) : ∀ t, cntT p n t (fun _ => 1) = p ^ (n * t)
  | 0 => rfl
  | t + 1 => by
    show cntV p n (fun _ => cntT p n t (fun _ => 1)) = p ^ (n * (t + 1))
    rw [cntV_congr p n _ (fun _ => p ^ (n * t)) (fun _ => cntT_one p n t), cntV_const, pow_mul_add]

theorem pow_pos' {p : Nat} (hp : 0 < p) : ∀ m, 0 < p ^ m
  | 0 => Nat.lt_succ_self 0
  | m + 1 => Nat.mul_le_mul (pow_pos' hp m) hp

theorem lt_of_mul_lt {c x y : Nat} (h : c * x < c * y) : x < y :=
  match Nat.lt_or_ge x y with
  | Or.inl h1 => h1
  | Or.inr h1 => (lt_irr (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left c h1))).elim

theorem mul_lt_right {g P q : Nat} (hg : g < P) (hq : 0 < q) : g * q < P * q := by
  have e : (g + 1) * q = g * q + q := Nat.succ_mul g q
  have h1 : (g + 1) * q ≤ P * q := Nat.mul_le_mul_right q hg
  rw [e] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hq) h1

/-- **A good seed for the whole layer.** -/
theorem good_seed {p : Nat} (hp : 0 < p) (n t : Nat) (Bs : List (List (List Nat) → Nat)) (hr : AllRare p n t Bs)
    (hG : Bs.length < p ^ t) : ∃ s, TupB p n t s ∧ anyI Bs s = 0 := by
  have h1 := union_rounds p n t Bs hr
  have h2 : Bs.length * p ^ (n * t) < p ^ t * p ^ (n * t) := mul_lt_right hG (pow_pos' hp _)
  have h3 : cntT p n t (anyI Bs) < cntT p n t (fun _ => 1) := by
    rw [cntT_one]; exact lt_of_mul_lt (Nat.lt_of_le_of_lt h1 h2)
  match cntT_lt p n t _ _ h3 with
  | ⟨s, hs, h4⟩ => exact ⟨s, hs, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h4)⟩

end LibAccGoodSeed

#print axioms LibAccGoodSeed.sumN_lt
#print axioms LibAccGoodSeed.cntV_lt
#print axioms LibAccGoodSeed.cntT_lt
#print axioms LibAccGoodSeed.cntT_one
#print axioms LibAccGoodSeed.pow_pos'
#print axioms LibAccGoodSeed.lt_of_mul_lt
#print axioms LibAccGoodSeed.mul_lt_right
#print axioms LibAccGoodSeed.good_seed

#print axioms LibAccGoodSeed.lt_irr
