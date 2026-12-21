/-
  lib/acc/AccEwAF5.lean — T46 shared library, P vs NP cell 4 (A3-EW), step A5d2 closed in window 5's requested form
  (REQUESTS 2026-12-19 18:35): Razborov–Smolensky over F_2 for AF formulas with MOD 2 gates. For every formula f with
  ModP2 f and every OR/AND fan-in ≤ K, and every t ≥ 1, a search over the t-tuples of K-bit masks finds τ with
      apA τ f of F_2-degree ≤ t^(dpA f)   and   2^t · errCnt ell f τ ≤ 2^ell · szA f,
  where errCnt counts the ell-bit inputs y with apA τ f y ≠ evA (asgB y) f (a count, no excluded middle). The τ is
  found by "some element is at most the average" (ex_le_avg), no random choice.
    errCnt, err_le_bad       errors only where some gate fails
    ex_le_avg                Σ g ≤ |l| · B, l nonempty ⇒ some x ∈ l has g x ≤ B
    rs_f2                    the statement above
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwAF4

namespace LibAccEwAF5
open Found.Pnp815 LibAccSmallBias LibAccFqRounds LibAccUnionL LibAccEwSplit LibAccEwHit LibAccEwSZ LibAccEwOrT
  LibAccEwAF1 LibAccEwAF2 LibAccEwAF3 LibAccEwAF4 LibAccEwMulti

/-- the number of ell-bit inputs on which the approximation is wrong. -/
def errCnt (ell : Nat) (f : AF) (τ : List (List Bool)) : Nat :=
  sumS (fun y => LibAccMultilin.bv (xor (apA τ f y) (evA (asgB y) f))) (cube ell)

theorem err_le_bad (f : AF) (hm : ModP2 f) (τ : List (List Bool)) (y : List Bool) :
    LibAccMultilin.bv (xor (apA τ f y) (evA (asgB y) f)) ≤ LibAccMultilin.bv (badA τ y f) := by
  cases hb : badA τ y f with
  | true => cases xor (apA τ f y) (evA (asgB y) f) <;> decide
  | false =>
    rw [ap_ok τ y f hm hb]
    cases evA (asgB y) f <;> decide

/-- **Some element is at most the average.** -/
theorem ex_le_avg {X : Type} (g : X → Nat) (Q : X → Prop) (B : Nat) : ∀ l : List X, AllQ Q l → 0 < l.length →
    sumS g l ≤ l.length * B → ∃ x, Q x ∧ g x ≤ B
  | [], _, h, _ => absurd h (Nat.lt_irrefl 0)
  | x :: l, ⟨hx, hl⟩, _, hs =>
    match Nat.decLe (g x) B with
    | isTrue h => ⟨x, hx, h⟩
    | isFalse h => by
      have hs' : g x + sumS g l ≤ l.length * B + B := by
        have e : (l.length + 1) * B = l.length * B + B := Nat.succ_mul _ _
        exact e ▸ hs
      cases l with
      | nil =>
        exfalso
        have h0 : g x + 0 ≤ 0 * B + B := hs'
        rw [Nat.add_zero, Nat.zero_mul, Nat.zero_add] at h0
        exact h h0
      | cons y l' =>
        have hB : B + 1 ≤ g x := Nat.gt_of_not_le h
        have h1 : sumS g (y :: l') + 1 + B ≤ (y :: l').length * B + B := by
          refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.add_le_add_right hB _) hs')
          generalize sumS g (y :: l') = S; lib_nat
        have h2 := LibAccEwGreedy.le_of_add_r B h1
        exact ex_le_avg g Q B (y :: l') hl (Nat.zero_lt_succ _) (Nat.le_of_succ_le h2)

theorem len_T (K t : Nat) : (tupL (cube K) t).length = (2 ^ K) ^ t := by
  rw [← LibAccEwMulti.len_sum, len_tup, LibAccEwMulti.len_sum, LibAccEwAvg.len_cube]

/-- **Razborov–Smolensky over F_2 for AF formulas with MOD 2 gates.** -/
theorem rs_f2 (ell K t : Nat) (ht : 1 ≤ t) (f : AF) (hm : ModP2 f) (hK : FanK K f) :
    ∃ τ : List (List Bool), (AllLen K τ ∧ τ.length = t) ∧ DegB ell (t ^ dpA f) (apA τ f) ∧
      2 ^ t * errCnt ell f τ ≤ 2 ^ ell * szA f := by
  have hsum : sumS (fun τ => 2 ^ t * errCnt ell f τ) (tupL (cube K) t) ≤
      (tupL (cube K) t).length * (2 ^ ell * szA f) := by
    have s1 : sumS (fun τ => errCnt ell f τ) (tupL (cube K) t) ≤
        sumS (fun y => sumS (fun τ => LibAccMultilin.bv (badA τ y f)) (tupL (cube K) t)) (cube ell) := by
      rw [LibAccEwProb.swap_sum (fun y τ => LibAccMultilin.bv (badA τ y f))]
      exact sumS_le (fun τ => sumS_le (fun y => err_le_bad f hm τ y) _) _
    have s2 : sumS (fun y => sumS (fun τ => LibAccMultilin.bv (badA τ y f)) (tupL (cube K) t) * 2 ^ t) (cube ell) ≤
        sumS (fun _ => gcA f * (2 ^ K) ^ t) (cube ell) :=
      sumS_le (fun y => by rw [Nat.mul_comm]; exact bad_cnt K t y f hK) _
    rw [sumS_mul, sumS_const, LibAccEwMulti.len_sum, LibAccEwAvg.len_cube] at s2
    have s3 : sumS (fun τ => 2 ^ t * errCnt ell f τ) (tupL (cube K) t) =
        sumS (fun τ => errCnt ell f τ) (tupL (cube K) t) * 2 ^ t := by
      rw [← sumS_mul]; exact sumS_congr (fun τ => Nat.mul_comm _ _) _
    rw [s3, len_T]
    refine Nat.le_trans (Nat.mul_le_mul_right _ s1) (Nat.le_trans s2 ?_)
    have hg := gc_le_sz f
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2 ^ ell) hg))
    generalize gcA f = G; generalize (2 ^ K) ^ t = N; generalize 2 ^ ell = P; lib_nat
  have hpos : 0 < (tupL (cube K) t).length := by
    rw [len_T]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (LibAccEwParam.one_le_pow _ (LibAccEwParam.one_le_pow 2 (Nat.le_succ 1) K) t)
  have ⟨τ, ⟨hτK, hτt⟩, hτ⟩ := ex_le_avg _ _ _ _ (all_tup K (cube K) (LibAccEwAvg.all_cube K) t) hpos hsum
  exact ⟨τ, ⟨hτK, hτt⟩, deg_up ell _ _ _ (deg_ap ell t τ hτt f) (dg_pow t ht f), hτ⟩

end LibAccEwAF5

#print axioms LibAccEwAF5.err_le_bad
#print axioms LibAccEwAF5.ex_le_avg
#print axioms LibAccEwAF5.len_T
#print axioms LibAccEwAF5.rs_f2
