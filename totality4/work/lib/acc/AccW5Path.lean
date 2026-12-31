/-
  lib/acc/AccW5Path.lean — T46 shared library, P vs NP cell 5' (round 1590, route F8' step 3). Depth-two circuits for
  W5-STCONN: for every output (a, b) and every input t = 25 (k + 1) + 5 c + d of a middle layer (k + 3 <= n), the
  top gate of (a, b) reads, with a nonzero weight, some first-layer gate that reads t with a nonzero weight
  (path_need, stated as 1 <= sum_i nz(w2 o i) * nz(w1 i t)), and t is inside the first layer's range. This is the
  wire-path form of dep_full, the input of the depth-two counting of route F8'.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Dep
namespace LibAccW5Path
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW5Par (nz)
open LibAccW5Reach (rch)
open LibAccW5Split (bI)
open LibAccW5SplitG (layG upG)
open LibAccDep3Wire (gsum_eq0)
open LibAccW5Dep (xq tg tg_diff dep_full)

theorem nz_mul_zero (a b : Nat) (h : nz a * nz b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ a' =>
    cases b with
    | zero => exact Or.inr rfl
    | succ b' => exact Nat.noConfusion h

/-- **path_need**: in a two-layer circuit for W5, every output reaches every middle input through a nonzero path. -/
theorem path_need (n k a b c d R1 R2 : Nat) (w1 h1 w2 h2 : Nat → Nat → Nat)
    (hn : k + 3 ≤ n) (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5)
    (hcomp : ∀ (x : Nat → Bool) (p q : Nat), p < 5 → q < 5 →
      upG [(R1, w1, h1), (R2, w2, h2)] (fun t => bI (x t)) (5 * p + q) = bI (rch x n p q)) :
    25 * (k + 1) + (5 * c + d) < R1 ∧
    1 ≤ gsum (fun i => nz (w2 (5 * a + b) i) * nz (w1 i (25 * (k + 1) + (5 * c + d)))) R2 := by
  have df := dep_full [(R1, w1, h1), (R2, w2, h2)] n k a b c d hn ha hb hc hd hcomp
  generalize ht : 25 * (k + 1) + (5 * c + d) = t
  have hdiff : ∀ s, bI (xq (tg k a b c d true) s) = bI (xq (tg k a b c d false) s) ∨ s = t := fun s =>
    match tg_diff k a b c d s with
    | Or.inl e => Or.inl (by rw [e])
    | Or.inr e => Or.inr (e.trans ht)
  generalize xq (tg k a b c d true) = x1 at df hdiff
  generalize xq (tg k a b c d false) = x0 at df hdiff
  generalize 5 * a + b = o at df ⊢
  -- equal first-layer values at gate i when w1 i t = 0, or t outside the range
  have agree1 : ∀ i, (R1 ≤ t ∨ w1 i t = 0) →
      layG R1 w1 h1 (fun s => bI (x1 s)) i = layG R1 w1 h1 (fun s => bI (x0 s)) i := by
    intro i hz
    show h1 i (gsum (fun s => w1 i s * bI (x1 s)) R1) = h1 i (gsum (fun s => w1 i s * bI (x0 s)) R1)
    rw [gsum_congr (fun s => w1 i s * bI (x1 s)) (fun s => w1 i s * bI (x0 s)) R1 (fun s hs => by
      cases hdiff s with
      | inl e => rw [e]
      | inr e =>
        cases hz with
        | inl hR => rw [e] at hs; exact absurd hs (Nat.not_lt_of_le hR)
        | inr hw => rw [e, hw, Nat.zero_mul, Nat.zero_mul])]
  have out : ∀ (F : Nat → Nat), (∀ i, i < R2 → w2 o i * layG R1 w1 h1 (fun s => bI (x1 s)) i
      = w2 o i * layG R1 w1 h1 (fun s => bI (x0 s)) i) →
      upG [(R1, w1, h1), (R2, w2, h2)] (fun s => bI (x1 s)) o = upG [(R1, w1, h1), (R2, w2, h2)] (fun s => bI (x0 s)) o := by
    intro _ hF
    show h2 o (gsum (fun i => w2 o i * layG R1 w1 h1 (fun s => bI (x1 s)) i) R2)
      = h2 o (gsum (fun i => w2 o i * layG R1 w1 h1 (fun s => bI (x0 s)) i) R2)
    rw [gsum_congr _ _ R2 hF]
  have bad : ∀ (hz : ∀ i, i < R2 → (R1 ≤ t ∨ w2 o i = 0 ∨ w1 i t = 0)), False := by
    intro hz
    have e := out (fun _ => 0) (fun i hi => by
      cases hz i hi with
      | inl hR => rw [agree1 i (Or.inl hR)]
      | inr h' =>
        cases h' with
        | inl hw2 => rw [hw2, Nat.zero_mul, Nat.zero_mul]
        | inr hw1 => rw [agree1 i (Or.inr hw1)])
    rw [df.1, df.2] at e
    exact Nat.noConfusion e
  refine ⟨?_, ?_⟩
  · cases Nat.lt_or_ge t R1 with
    | inl h' => exact h'
    | inr h' => exact (bad (fun _ _ => Or.inl h')).elim
  · cases hq : gsum (fun i => nz (w2 o i) * nz (w1 i t)) R2 with
    | zero =>
      exact (bad (fun i hi => Or.inr (match nz_mul_zero _ _ (gsum_eq0 _ R2 hq i hi) with
        | Or.inl h2' => Or.inl h2'
        | Or.inr h1' => Or.inr h1'))).elim
    | succ m => exact Nat.succ_le_succ (Nat.zero_le m)

end LibAccW5Path

#print axioms LibAccW5Path.nz_mul_zero
#print axioms LibAccW5Path.path_need
