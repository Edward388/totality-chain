import lib.acc.AccRHard1
import lib.acc.AccDagAnd
/-
  lib/acc/AccRHard1And.lean — T46 shared library, P vs NP cell 5' (round 400, request of window 5, 20:41): AND under
  the base-point-1 restriction. andB_emb1: AND_n on emb1 P y is AND on the |P| free bits, andB (emb1 P y) n =
  andB y (cntS P n). hard6_congr1: Hard6 only reads its target pointwise. and_rhard1: any Hard6 bound for AND_k
  with 10(s+1) ≤ k (window 5's found/Pnp2569.hard6_andD has exactly this form) gives RHard1 (AND_n) n 10, and
  and_nlogn1: depth-2 MOD_6 circuits (any output map) computing AND_n then need Omega(n log n) wires.
    andB_emb1, hard6_congr1, and_rhard1, and_nlogn1
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccRHard1And
open LibMod (md)
open LibAccDep2Sep (gsum cntS gval)
open LibAccDep2Hard (Hard6)
open LibAccDagAnd (andB)
open LibAccRHard1 (emb1 RHard1 dep2_nlogn1)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)

theorem andB_emb1 (P y : Nat → Bool) : ∀ n, andB (emb1 P y) n = andB y (cntS P n)
  | 0 => rfl
  | n + 1 => by
    show (andB (emb1 P y) n && (!P n || y (cntS P n))) = andB y (cntS P n + cond (P n) 1 0)
    rw [andB_emb1 P y n]
    cases P n with
    | true => rfl
    | false =>
      show (andB y (cntS P n) && true) = andB y (cntS P n)
      cases andB y (cntS P n) <;> rfl

theorem hard6_congr1 (g h : (Nat → Bool) → Bool) (k s : Nat) (e : ∀ y, g y = h y) (H : Hard6 g k s) : Hard6 h k s :=
  fun A Out hs ho => H A Out hs (fun y => (ho y).trans (e y).symm)

/-- **AND is RHard1 with C = 10**, from a Hard6 bound for AND. -/
theorem and_rhard1 (hA : ∀ k s, 10 * (s + 1) ≤ k → Hard6 (fun y => andB y k) k s) (n : Nat) :
    RHard1 (fun x => andB x n) n 10 := fun P s h =>
  hard6_congr1 _ _ _ _ (fun y => (andB_emb1 P y n).symm)
    (hA (cntS P n) (s + 1) h)

/-- **AND_n needs Omega(n log n) wires in depth-2 MOD_6 circuits.** -/
theorem and_nlogn1 (hA : ∀ k s, 10 * (s + 1) ≤ k → Hard6 (fun y => andB y k) k s) (m : Nat) (a h : Nat → Nat → Nat)
    (r : Nat) (T : Nat → Bool) (J : Nat) (hJ : 8 * 10 * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (gval (m + 1) a h x) r)) = andB x (m + 1)) :
    2 * (m + 1) * J ≤ 8 * 10 * gsum (fun i => cX (Ns a i) (m + 1)) r + (m + 1) :=
  dep2_nlogn1 m a h r T (fun x => andB x (m + 1)) 10 J (by decide) (and_rhard1 hA (m + 1)) hJ hc

end LibAccRHard1And

#print axioms LibAccRHard1And.andB_emb1
#print axioms LibAccRHard1And.hard6_congr1
#print axioms LibAccRHard1And.and_rhard1
#print axioms LibAccRHard1And.and_nlogn1
