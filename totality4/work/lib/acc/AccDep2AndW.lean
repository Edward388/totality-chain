/-
  lib/acc/AccDep2AndW.lean — T46 shared library, P vs NP cell 5' (round 1045, wall W60 at depth 2 for AND).
  Complementing the inputs keeps depth and wires: a MOD_6 gate with weights a on !y is the gate with weights 5 a on y
  shifted by the constant sum of a (sw_neg, sw_five, gate_neg), and 5 a has no more nonzero weights mod 6 than a
  (ns_le). With AND_n(!y) = !OR_n(y) (all_neg), AccDep2OrW.dep2_or gives: a depth-2 MOD_6 circuit computing AND_n
  on n inputs with W wires satisfies 2 n J <= 80 (n + W) + n whenever 80 2^J <= n (dep2_and).
    allT (definition); all_neg, sw_neg, sw_five, md6_six, gate_neg, ns_le, dep2_and
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDep2OrW
import lib.acc.AccSep3
namespace LibAccDep2AndW
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashAvg (cX gsum_le)
open LibAccHashCnt (ind)
open LibAccMod2Affine (sw)
open LibAccDep2Wire (Ns)
open LibAccSep3 (md_mul0 md_mul0r md6_zero)

/-- AND of the first n bits. -/
def allT (x : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allT x n && x n

theorem all_neg (y : Nat → Bool) : ∀ n, allT (fun j => !y j) n = !(LibAccDavCover.anyT y n)
  | 0 => rfl
  | n + 1 => by
    show (allT (fun j => !y j) n && !y n) = !(LibAccDavCover.anyT y n || y n)
    rw [all_neg y n]
    cases LibAccDavCover.anyT y n <;> cases y n <;> rfl

theorem sw_neg (a : Nat → Nat) (y : Nat → Bool) : ∀ n, sw a (fun j => !y j) n + sw a y n = sw a (fun _ => true) n
  | 0 => rfl
  | n + 1 => by
    show sw a (fun j => !y j) n + cond (!y n) (a n) 0 + (sw a y n + cond (y n) (a n) 0) =
      sw a (fun _ => true) n + a n
    rw [← sw_neg a y n]
    cases y n
    · show sw a (fun j => !y j) n + a n + (sw a y n + 0) = sw a (fun j => !y j) n + sw a y n + a n
      lib_nat
    · show sw a (fun j => !y j) n + 0 + (sw a y n + a n) = sw a (fun j => !y j) n + sw a y n + a n
      lib_nat

theorem sw_five (a : Nat → Nat) (y : Nat → Bool) : ∀ n, sw (fun j => 5 * a j) y n = 5 * sw a y n
  | 0 => rfl
  | n + 1 => by
    show sw (fun j => 5 * a j) y n + cond (y n) (5 * a n) 0 = 5 * (sw a y n + cond (y n) (a n) 0)
    rw [sw_five a y n]
    cases y n
    · show 5 * sw a y n + 0 = 5 * (sw a y n + 0); lib_nat
    · show 5 * sw a y n + 5 * a n = 5 * (sw a y n + a n); lib_nat

theorem md6_six (s : Nat) : md 6 (6 * s) = 0 := md_mul0 6 s (by decide)

/-- complementing the inputs: the value of a MOD_6 gate on !y is a fixed shift of the gate with weights 5 a on y. -/
theorem gate_neg (a : Nat → Nat) (y : Nat → Bool) (n : Nat) :
    md 6 (sw a (fun j => !y j) n) = md 6 (sw a (fun _ => true) n + md 6 (sw (fun j => 5 * a j) y n)) := by
  rw [md_add_r (by decide : 0 < 6), sw_five, ← sw_neg a y n]
  have e : sw a (fun j => !y j) n + sw a y n + 5 * sw a y n = sw a (fun j => !y j) n + 6 * sw a y n := by lib_nat
  rw [e, ← md_add_r (by decide : 0 < 6) _ (6 * sw a y n), md6_six, Nat.add_zero]

theorem ns_le (a : Nat → Nat → Nat) (i : Nat) :
    ∀ n, cX (Ns (fun i t => 5 * a i t) i) n ≤ cX (Ns a i) n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    refine Nat.add_le_add (ns_le a i n) ?_
    show ind (!(Nat.beq (md 6 (5 * a i n)) 0)) ≤ ind (!(Nat.beq (md 6 (a i n)) 0))
    cases e : Nat.beq (md 6 (a i n)) 0 with
    | false => cases Nat.beq (md 6 (5 * a i n)) 0 <;> decide
    | true =>
      have z : md 6 (5 * a i n) = 0 := md_mul0r 5 (a i n) (Nat.eq_of_beq_eq_true e)
      rw [z]; decide

/-- **n log n wires for AND at depth 2.** A depth-2 MOD_6 circuit (any output maps, any top map) computing AND_n on
    n = m + 1 inputs with W wires satisfies 2 n J <= 80 (n + W) + n whenever 80 2^J <= n. -/
theorem dep2_and (m r J : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hJ : 80 * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => h i (md 6 (sw (a i) x (m + 1)))) r)) = allT x (m + 1)) :
    2 * (m + 1) * J ≤ 80 * ((m + 1) + gsum (fun i => cX (Ns a i) (m + 1)) r) + (m + 1) := by
  have main := LibAccDep2OrW.dep2_or m r J (fun i t => 5 * a i t)
    (fun i v => h i (md 6 (sw (a i) (fun _ => true) (m + 1) + v))) (fun v => !T v) hJ (fun y => by
      have q := hc (fun j => !y j)
      rw [all_neg] at q
      show (!T (md 6 (gsum (fun i => h i (md 6 (sw (a i) (fun _ => true) (m + 1) +
        md 6 (sw (fun j => 5 * a i j) y (m + 1))))) r))) = LibAccDavCover.anyT y (m + 1)
      rw [gsum_congr _ (fun i => h i (md 6 (sw (a i) (fun j => !y j) (m + 1)))) r (fun i _ => by rw [gate_neg]), q]
      cases LibAccDavCover.anyT y (m + 1) <;> rfl)
  refine Nat.le_trans main (Nat.add_le_add_right (Nat.mul_le_mul_left 80 (Nat.add_le_add_left ?_ _)) _)
  exact gsum_le _ _ r (fun i _ => ns_le a i (m + 1))

end LibAccDep2AndW

#print axioms LibAccDep2AndW.all_neg
#print axioms LibAccDep2AndW.sw_neg
#print axioms LibAccDep2AndW.sw_five
#print axioms LibAccDep2AndW.md6_six
#print axioms LibAccDep2AndW.gate_neg
#print axioms LibAccDep2AndW.ns_le
#print axioms LibAccDep2AndW.dep2_and
