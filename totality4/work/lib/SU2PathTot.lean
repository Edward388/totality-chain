/-
  lib/SU2PathTot.lean — T46 shared library: total counts of half-line walks from the reflection principle (lib/SU2PathRefl).
    add_sub_self (n + m) − m = n  (core Nat.add_sub_cancel uses propext)
    Pw_sub       Pw(b, i, c) = Fr(b, |i − c|) − Fr(b, i + c + 2)
    Fr_anti      Fr(b, c + 2) ≤ Fr(b, c)
    sN_split     Σ_(r<a+n) f r = Σ_(r<a) f r + Σ_(r<n) f (a + r)
    sum_ad_low   Σ_(c≤i) f |i − c| = Σ_(k≤i) f k
    sum_ad_high  Σ_(r<n) f |i − (i + 1 + r)| = Σ_(r<n) f (r + 1)
    tot_refl     Σ_(c<i+1+n) Pw(b, i, c) + Σ_(c<i+1+n) Fr(b, i + c + 2) = Σ_(k≤i) Fr(b, k) + Σ_(r<n) Fr(b, r + 1)
    tot_check    spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2PathRefl

namespace LibSU2PathTot
open LibSatoTateExp (Bf)
open LibBinom LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2PathSym LibSU2PathMoments LibSU2BfMoments LibSU2PathFar
  LibSU2PathRefl

theorem succ_sub_succ' (a : Nat) : ∀ b, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => by show Nat.pred ((a + 1) - (b + 1)) = Nat.pred (a - b); rw [succ_sub_succ' a b]

theorem add_sub_self (n : Nat) : ∀ m, (n + m) - m = n
  | 0 => rfl
  | m + 1 => by show (n + m + 1) - (m + 1) = n; rw [succ_sub_succ']; exact add_sub_self n m

/-- **Pw as a difference of free counts.** -/
theorem Pw_sub (b i c : Nat) : Pw b i c = Fr b (ad i c) - Fr b (i + c + 2) := by
  rw [← refl_path b i c]; exact (add_sub_self _ _).symm

/-- **Free counts decrease in steps of two.** -/
theorem Fr_anti (b c : Nat) : Fr b (c + 2) ≤ Fr b c := by
  rw [← ballot b c]; exact Nat.le_add_left _ _

theorem sN_split (f : Nat → Nat) (a : Nat) : ∀ n, sN f (a + n) = sN f a + sN (fun r => f (a + r)) n
  | 0 => rfl
  | n + 1 => by
    show sN f (a + n) + f (a + n) = sN f a + (sN (fun r => f (a + r)) n + f (a + n))
    rw [sN_split f a n, Nat.add_assoc]

/-- **Σ_(c≤i) f |i − c| = Σ_(k≤i) f k.** -/
theorem sum_ad_low (f : Nat → Nat) : ∀ i, sN (fun c => f (ad i c)) (i + 1) = sN f (i + 1)
  | 0 => rfl
  | i + 1 => by
    rw [sN_front (fun c => f (ad (i + 1) c)) (i + 1)]
    show f (i + 1) + sN (fun c => f (ad i c)) (i + 1) = sN f (i + 1) + f (i + 1)
    rw [sum_ad_low f i]; exact Nat.add_comm _ _

theorem ad_up : ∀ i r, ad i (i + 1 + r) = r + 1
  | 0, r => by show 0 + 1 + r = r + 1; lib_nat
  | i + 1, r => by rw [show i + 1 + 1 + r = (i + 1 + r) + 1 by lib_nat]; exact ad_up i r

/-- **Above the start: Σ_(r<n) f |i − (i + 1 + r)| = Σ_(r<n) f (r + 1).** -/
theorem sum_ad_high (f : Nat → Nat) (i n : Nat) :
    sN (fun r => f (ad i (i + 1 + r))) n = sN (fun r => f (r + 1)) n :=
  sN_congr _ _ (fun r => by rw [ad_up]) n

/-- **Total count from the reflection principle.** -/
theorem tot_refl (b i n : Nat) :
    sN (fun c => Pw b i c) (i + 1 + n) + sN (fun c => Fr b (i + c + 2)) (i + 1 + n)
      = sN (fun k => Fr b k) (i + 1) + sN (fun r => Fr b (r + 1)) n := by
  rw [← sN_add, sN_congr (fun c => Pw b i c + Fr b (i + c + 2)) (fun c => Fr b (ad i c)) (fun c => refl_path b i c),
    sN_split, sum_ad_low (fun k => Fr b k) i, sum_ad_high (fun k => Fr b k) i n]

/-- **Spot checks.** -/
theorem tot_check : Pw 6 1 3 = Fr 6 2 - Fr 6 6 ∧ sN (fun c => Pw 5 1 c) 9 = 20 ∧
    sN (fun k => Fr 5 k) 2 + sN (fun r => Fr 5 (r + 1)) 7 = 26 := by decide

end LibSU2PathTot

#print axioms LibSU2PathTot.add_sub_self
#print axioms LibSU2PathTot.Pw_sub
#print axioms LibSU2PathTot.Fr_anti
#print axioms LibSU2PathTot.sN_split
#print axioms LibSU2PathTot.sum_ad_low
#print axioms LibSU2PathTot.sum_ad_high
#print axioms LibSU2PathTot.tot_refl
#print axioms LibSU2PathTot.tot_check

#print axioms LibSU2PathTot.succ_sub_succ'
#print axioms LibSU2PathTot.ad_up
