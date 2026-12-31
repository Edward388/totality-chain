/-
  lib/acc/AccW66Sub.lean — T46 shared library, P vs NP cell 5' (round 977, W66mix route (S)). **The quadratic
  cut bound on a subcube.** ext n' y keeps the inputs below n' and fixes the others to 1; under it every weighted
  sum is the free sum plus the constant tl (sw_ext), so the fixed inputs move into the gate functions and
  AccW65Proof.main_gen applies to the restricted circuit. main_genS: if an XOR of MOD_6 gates (weights below 6) on
  n inputs computes T on that subcube and Lf (Jb x y beta) n' T is nonzero for every pair across the cut hh, then
  hh (n' - hh) <= 48 W with W the wires of the whole circuit. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW65Proof
import lib.acc.AccB3Main
import lib.acc.AccSig3Xor
namespace LibAccW66Sub
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf)
open LibAccSurvDP (Jb)
open LibAccW65Sum (gs_le)
open LibMod (md)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXorTop (xsF)
open LibAccGateMerge (xsF_congr)
open LibAccSig3Xor (xsF_comp)
open LibAccW65Stmt (wiresM)

/-- Inputs below n' free, the others fixed to 1. -/
def ext (n' : Nat) (y : Nat → Bool) : Nat → Bool := fun i => cond (Nat.blt i n') (y i) true

/-- The weight of the fixed part. -/
def tl (a : Nat → Nat) (n' : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => tl a n' k + a (n' + k)

theorem blt_add (n' k : Nat) : Nat.blt (n' + k) n' = false := by
  cases h : Nat.blt (n' + k) n'
  · rfl
  · have h1 : n' + k + 1 ≤ n' := Nat.le_of_ble_eq_true h
    have h2 : n' + 1 ≤ n' := Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n' k)) h1
    exact absurd h2 (Nat.not_succ_le_self n')

theorem sw_ext (a : Nat → Nat) (y : Nat → Bool) (n' : Nat) : ∀ k, sw a (ext n' y) (n' + k) = sw a y n' + tl a n' k
  | 0 => sw_congr a _ _ n' (fun i hi => by
      show cond (Nat.blt i n') (y i) true = y i
      rw [show Nat.blt i n' = true from Nat.ble_eq_true_of_le hi]; rfl)
  | k + 1 => by
    show sw a (ext n' y) (n' + k) + cond (cond (Nat.blt (n' + k) n') (y (n' + k)) true) (a (n' + k)) 0
      = sw a y n' + (tl a n' k + a (n' + k))
    rw [sw_ext a y n' k, blt_add]
    show sw a y n' + tl a n' k + a (n' + k) = sw a y n' + (tl a n' k + a (n' + k))
    rw [Nat.add_assoc]

/-- **main_gen on a subcube.** If an XOR of MOD_6 gates on n inputs computes T on the subcube where the inputs from n'
    on are fixed to 1, every cut hh of the free inputs with Lf (Jb x y beta) n' T nonzero across it costs
    hh (n' - hh) <= 48 W wires. -/
theorem main_genS (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n n' hh : Nat)
    (ha : ∀ g i, a g i < 6) (hn : n' ≤ n) (hhn : hh ≤ n')
    (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r (ext n' y) = T y)
    (hT : ∀ x y β, x < hh → hh ≤ y → y < n' → Lf (Jb x y β) n' T ≠ .z) :
    hh * (n' - hh) ≤ 48 * wiresM a r n := by
  obtain ⟨k, hk⟩ := Nat.le.dest hn
  let h' : Nat → Nat → Bool := fun g v => h g (md 6 (tl (a g) n' k + v))
  have gate : ∀ y g, h' g (md 6 (sw (a g) y n')) = h g (md 6 (sw (a g) (ext n' y) n)) := fun y g => by
    show h g (md 6 (tl (a g) n' k + md 6 (sw (a g) y n'))) = _
    rw [← hk, sw_ext, LibMod.md_add_r (by decide), Nat.add_comm (tl (a g) n' k)]
  have hC' : ∀ y, xsF (fun g y => h' g (md 6 (sw (a g) y n'))) r y = T y := fun y => by
    rw [xsF_congr _ (fun i y => (fun i y => h i (md 6 (sw (a i) y n))) i (ext n' y)) y r (fun i _ => gate y i),
      xsF_comp (fun i y => h i (md 6 (sw (a i) y n))) (ext n') y r]
    exact hC y
  refine Nat.le_trans (LibAccW65Proof.main_gen T h' a r n' hh ha hhn hC' hT) (Nat.mul_le_mul_left 48 ?_)
  exact gs_le _ _ r (fun g _ => LibAccB3Main.pre_le _ n' n hn)

end LibAccW66Sub

#print axioms LibAccW66Sub.ext
#print axioms LibAccW66Sub.tl
#print axioms LibAccW66Sub.blt_add
#print axioms LibAccW66Sub.sw_ext
#print axioms LibAccW66Sub.main_genS
