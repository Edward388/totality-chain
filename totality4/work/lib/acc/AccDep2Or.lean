/-
  lib/acc/AccDep2Or.lean — T46 shared library, P vs NP cell 5' (round 455, wall W60: depth-2 separation with target OR).
  The CGPT separating-set step at depth 2 (AccDep2Sep, AccDep2Sub) with OR as the target instead of MOD_5: since OR
  separates every nonzero input from 0, AccOrDav.or_forms needs only a nonempty zero-sum subset (AccUDav6, quadratic)
  and no condition on the size mod q. If every gate outside S reads at most one X-input (mod 6), a depth-2 MOD_6
  circuit (any output map T) does not compute OR once (2s+1)(s+1) <= |X|, s = |S| + 1 (dep2_sep_or on all inputs,
  dep2_sub_or on a subcube X = {P}; anyB_emb: OR of the embedded input is OR over X).
    anyB_emb, anyB_pos, dep2_sep_or, dep2_sub_or
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOrDav
import lib.acc.AccDep2Sub
namespace LibAccDep2Or
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw beq_ne)
open LibAccDep2Sep (gsum cntS selF cnt_lt gval Sep Fm dep2_inv)
open LibAccDep2Sub (emb sw_emb sel_mem lnz lnz_lt lnz_spec)
open LibAccOrDav (anyB anyB_true anyB_false or_forms)

/-- OR of the embedded input is OR over the subcube. -/
theorem anyB_emb (P : Nat → Bool) (y : Nat → Bool) : ∀ n, anyB (emb P y) n = anyB y (cntS P n)
  | 0 => rfl
  | n + 1 => by
    show (anyB (emb P y) n || (P n && y (cntS P n))) = anyB y (cntS P n + cond (P n) 1 0)
    rw [anyB_emb P y n]
    cases P n
    · show (anyB y (cntS P n) || false) = anyB y (cntS P n + 0)
      rw [Bool.or_false]; rfl
    · rfl

theorem anyB_pos (x : Nat → Bool) (h : ∀ j, x j = false) : ∀ n, anyB x n = false
  | 0 => rfl
  | n + 1 => by show (anyB x n || x n) = false; rw [anyB_pos x h n, h n]; rfl

/-- **Depth-2 separation with target OR.** -/
theorem dep2_sep_or (S : Nat → Bool) (k : Nat) (a h : Nat → Nat → Nat) (J : Nat → Nat) (r : Nat) (T : Nat → Bool)
    (hsep : Sep S k a J r) (hk : (2 * (cntS S r + 1) + 1) * (cntS S r + 1 + 1) ≤ k)
    (hc : ∀ x, T (md 6 (gsum (gval k a h x) r)) = anyB x k) : False :=
  or_forms (cntS S r + 1) k (Fm S a h J r) hk (fun x => T (md 6 (gsum (gval k a h x) r)))
    (fun x ⟨j, hj, hx⟩ => by
      show T (md 6 (gsum (gval k a h x) r)) ≠ T (md 6 (gsum (gval k a h (fun _ => false)) r))
      rw [hc x, hc (fun _ => false), anyB_true x k j hj hx, anyB_false k]
      decide)
    (fun x y hf => by
      show T (md 6 (gsum (gval k a h x) r)) = T (md 6 (gsum (gval k a h y) r))
      rw [dep2_inv S k a h J r hsep x y hf])

/-- **Depth-2 separation with target OR, on a subcube X = {P}.** -/
theorem dep2_sub_or (P : Nat → Bool) (S : Nat → Bool) (n : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool)
    (hsep : ∀ i, i < r → S i = false → ∀ j j', j < n → j' < n → P j = true → P j' = true →
      Nat.beq (md 6 (a i j)) 0 = false → Nat.beq (md 6 (a i j')) 0 = false → j = j')
    (hk : (2 * (cntS S r + 1) + 1) * (cntS S r + 1 + 1) ≤ cntS P n)
    (hc : ∀ x, T (md 6 (gsum (gval n a h x) r)) = anyB x n) : False := by
  have kpos : 0 < cntS P n :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hk
  have npos : 0 < n := by
    cases n with
    | zero => exact absurd kpos (Nat.lt_irrefl 0)
    | succ m => exact Nat.succ_pos m
  let a' : Nat → Nat → Nat := fun i t => a i (selF P n t)
  let J' : Nat → Nat := fun i => cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0
  apply dep2_sep_or S (cntS P n) a' h J' r T _ hk
  · intro y
    have e := hc (emb P y)
    rw [anyB_emb P y n] at e
    have g : gsum (gval n a h (emb P y)) r = gsum (gval (cntS P n) a' h y) r := by
      apply LibAccDep2Sep.gsum_congr
      intro i _
      show h i (md 6 (sw (a i) (emb P y) n)) = h i (md 6 (sw (a' i) y (cntS P n)))
      rw [sw_emb P (a i) y n]
    rw [g] at e
    exact e
  · intro i hi hS
    have spec := lnz_spec P (a i) n (hsep i hi hS)
    cases hq : P (lnz P (a i) n)
    · refine ⟨?_, ?_⟩
      · show cond (P (lnz P (a i) n)) _ 0 < _
        rw [hq]; exact kpos
      · intro t ht _
        match sel_mem P n t ht with
        | ⟨m1, m2, _⟩ =>
          exact spec _ m1 m2 (fun e => by rw [← e, m2] at hq; exact absurd hq (by decide))
    · refine ⟨?_, ?_⟩
      · show cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0 < _
        rw [hq]; exact cnt_lt P _ n hq (lnz_lt P (a i) n npos)
      · intro t ht hne
        match sel_mem P n t ht with
        | ⟨m1, m2, m3⟩ =>
          exact spec _ m1 m2 (fun e => hne (by
            show t = cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0
            rw [hq, ← e, m3]; rfl))

end LibAccDep2Or

#print axioms LibAccDep2Or.anyB_emb
#print axioms LibAccDep2Or.anyB_pos
#print axioms LibAccDep2Or.dep2_sep_or
#print axioms LibAccDep2Or.dep2_sub_or
