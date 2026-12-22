/-
  lib/acc/AccSubbotIter.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 172 (Shrink, Sh3 amplification):
  k-fold averaged restriction. TT k S r is the total size, over all sequences of k (variable, value) choices with
  distinct variables from S, of the formula left after k normalise-and-fix steps. If every leaf lies in S, |S| = m and
  k < m, then TT k S F ≤ A k m · L(F) + B k m (tt_bound), where A (k+1) (j+2) = (2j+1)·A k (j+1) — the product of the
  factors (2m'−3) over the shrinking variable counts m' — and B collects the additive +1 terms. Dividing by the
  2^k·m!/(m−k)! sequences gives the expected size L·Π(1 − 3/(2m')) + small: the Andreev-Subbotovskaya p^{3/2} shrinkage
  in exact integer form.
    mem_er_of, inS_rs_er, inS_RN, cancel_avg, sum_bound, len_er_j, tt_bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubbotStep

namespace LibAccSubbotIter
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar LibAccSubbotAvg LibAccSubbotNorm LibAccSubbotStep

def TT : Nat → List Nat → Sum Bool BF → Nat
  | 0, _, r => lvR r
  | _ + 1, _, .inl _ => 0
  | k + 1, S, .inr F => sumL (fun i => TT k (er i S) (RN S i false F) + TT k (er i S) (RN S i true F)) S

def A : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, m => match m with
    | 0 => 0
    | 1 => 0
    | j + 2 => (2 * j + 1) * A k (j + 1)

def B : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => match m with
    | 0 => 0
    | 1 => 0
    | j + 2 => A k (j + 1) + 2 * (j + 2) * B k (j + 1)

theorem mem_er_of (i j : Nat) (hne : Nat.beq j i = false) : ∀ S : List Nat, memB j S = true → memB j (er i S) = true
  | [], h => h
  | k :: T, h => by
    show memB j (match Nat.beq k i with | true => T | false => k :: er i T) = true
    match hk : Nat.beq k i with
    | true =>
      have e : k = i := LibMod.beq_true hk
      subst e
      revert h
      show (Nat.beq j k || memB j T) = true → memB j T = true
      rw [hne]
      exact fun h => h
    | false =>
      show (Nat.beq j k || memB j (er i T)) = true
      revert h
      show (Nat.beq j k || memB j T) = true → (Nat.beq j k || memB j (er i T)) = true
      match Nat.beq j k with
      | true => exact fun _ => rfl
      | false => exact fun h => mem_er_of i j hne T h

theorem inS_rs_er (S : List Nat) (i : Nat) (c : Bool) : ∀ G : BF, outVar S G = none → inSR (er i S) (rs i c G)
  | .lit j b, h => by
    match hb : Nat.beq j i with
    | true =>
      rw [LibMod.beq_true hb, rs_lit]
      trivial
    | false =>
      have h1 : li i (BF.lit j b) = 0 := by
        show (match Nat.beq j i with | true => 1 | false => 0) = 0
        rw [hb]
      rw [rs_free i c _ h1]
      revert h
      show (match memB j S with | true => none | false => some j) = none →
        (match memB j (er i S) with | true => none | false => some j) = none
      match hm : memB j S with
      | false => exact fun h => (some_ne_none j h).elim
      | true => exact fun _ => by rw [mem_er_of i j hb S hm]
  | .and f g, h =>
    match inS_split S f g h with
    | ⟨hf, hg⟩ => inS_andR (er i S) _ _ (inS_rs_er S i c f hf) (inS_rs_er S i c g hg)
  | .or f g, h =>
    match inS_split S f g h with
    | ⟨hf, hg⟩ => inS_orR (er i S) _ _ (inS_rs_er S i c f hf) (inS_rs_er S i c g hg)

theorem inS_RN (S : List Nat) (i : Nat) (c : Bool) (F : BF) (h : outVar S F = none) : inSR (er i S) (RN S i c F) := by
  show inSR (er i S) (match nfAll S (lv F) F with | .inl v => .inl v | .inr G => rs i c G)
  have e := inS_nfAll S (lv F) F h
  revert e
  match nfAll S (lv F) F with
  | .inl _ => exact fun _ => trivial
  | .inr G => exact fun e => inS_rs_er S i c G e

theorem cancel_avg (s L j : Nat) (h : s + 3 * L ≤ 2 * (j + 2) * L + 1) : s ≤ (2 * j + 1) * L + 1 :=
  match Nat.lt_or_ge ((2 * j + 1) * L + 1) s with
  | Or.inr hge => hge
  | Or.inl hlt => absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt (3 * L))
      (Nat.le_trans h (Nat.le_of_eq (by lib_nat)))) (Nat.lt_irrefl _)

theorem sum_bound (a b : Nat) (f g : Nat → Nat) (S : List Nat) (h : ∀ i, memB i S = true → f i ≤ a * g i + b) :
    sumL f S ≤ a * sumL g S + S.length * b := by
  refine Nat.le_trans (sumL_le f (fun i => a * g i + b) S h) (Nat.le_of_eq ?_)
  rw [sumL_add (fun i => a * g i) (fun _ => b) S, sumL_mul, sumL_const]

theorem len_er_j (i j : Nat) (S : List Nat) (hi : memB i S = true) (hL : S.length = j + 2) : (er i S).length = j + 1 :=
  Nat.succ.inj ((len_er i S hi).trans hL)

/-- **k-fold shrinkage in integer form.** -/
theorem tt_bound : ∀ (k : Nat) (S : List Nat) (r : Sum Bool BF), nd S → k + 1 ≤ S.length → inSR S r →
    TT k S r ≤ A k S.length * lvR r + B k S.length
  | 0, _, r, _, _, _ => Nat.le_of_eq (by show lvR r = 1 * lvR r + 0; rw [Nat.one_mul]; rfl)
  | _ + 1, _, .inl _, _, _, _ => Nat.zero_le _
  | k + 1, S, .inr F, hS, hk, hI => by
    match hL : S.length, hk with
    | 0, hk => exact absurd hk (fun h => Nat.noConfusion (Nat.eq_zero_of_le_zero h))
    | 1, hk => exact absurd (Nat.le_of_succ_le_succ hk) (fun h => Nat.noConfusion (Nat.eq_zero_of_le_zero h))
    | j + 2, hk =>
      show sumL (fun i => TT k (er i S) (RN S i false F) + TT k (er i S) (RN S i true F)) S ≤
        (2 * j + 1) * A k (j + 1) * lv F + (A k (j + 1) + 2 * (j + 2) * B k (j + 1))
      have hpt : ∀ i, memB i S = true → TT k (er i S) (RN S i false F) + TT k (er i S) (RN S i true F) ≤
          A k (j + 1) * (lvR (RN S i false F) + lvR (RN S i true F)) + 2 * B k (j + 1) := fun i hi => by
        have hl := len_er_j i j S hi hL
        have hk' : k + 1 ≤ (er i S).length := by rw [hl]; exact Nat.le_of_succ_le_succ hk
        have h0 := tt_bound k (er i S) (RN S i false F) (nd_er i S hS) hk' (inS_RN S i false F hI)
        have h1 := tt_bound k (er i S) (RN S i true F) (nd_er i S hS) hk' (inS_RN S i true F hI)
        rw [hl] at h0 h1
        refine Nat.le_trans (Nat.add_le_add h0 h1) (Nat.le_of_eq ?_)
        generalize A k (j + 1) = a
        generalize B k (j + 1) = b
        generalize lvR (RN S i false F) = p
        generalize lvR (RN S i true F) = q
        lib_nat
      have hs := sum_bound (A k (j + 1)) (2 * B k (j + 1)) _ (fun i => lvR (RN S i false F) + lvR (RN S i true F)) S hpt
      have ha := avg_step S hS F hI
      rw [hL] at ha hs
      have hc := cancel_avg _ _ j ha
      have hn := lv_nfAll S (lv F) F
      refine Nat.le_trans hs ?_
      refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_trans hc
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) 1))) _) (Nat.le_of_eq ?_)
      generalize A k (j + 1) = a
      generalize B k (j + 1) = b
      generalize lv F = L
      lib_nat

end LibAccSubbotIter

#print axioms LibAccSubbotIter.mem_er_of
#print axioms LibAccSubbotIter.inS_rs_er
#print axioms LibAccSubbotIter.inS_RN
#print axioms LibAccSubbotIter.cancel_avg
#print axioms LibAccSubbotIter.sum_bound
#print axioms LibAccSubbotIter.len_er_j
#print axioms LibAccSubbotIter.tt_bound
