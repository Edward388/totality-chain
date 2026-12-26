/-
  lib/acc/AccW66One.lean — T46 shared library, P vs NP cell 5' (round 957, W66mix case of few odd-weight wires).
  **One large class suffices.** If s inputs lie in one class c, then s^2 <= n + 2P (P the same-class pairs x < y;
  one_class), so with the same-class nonvanishing hypothesis of w66cls, s^2 <= n + 2P and P^2 <= 2n (n + 1) 48 W
  (w66one). With s >= n/2 (at most n/2 inputs carry an odd weight) this gives W ~ n^2 / 1536. Lean 4 core only,
  proofs by hand, no axioms.
-/
import lib.acc.AccW66Final
namespace LibAccW66One
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf)
open LibAccSurvDP (Jb)
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum)
open LibAccW65Stmt (wiresM)

theorem pt_le (a b c : Nat) : ind (Nat.beq a c) * ind (Nat.beq b c) ≤ ind (Nat.beq a b) := by
  cases ha : Nat.beq a c
  · show 0 * _ ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _
  · cases hb : Nat.beq b c
    · show 1 * 0 ≤ _; exact Nat.zero_le _
    · rw [Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hb, LibMod.beq_self]; exact Nat.le_refl 1

/-- **A class of size s gives s^2 <= n + 2P.** -/
theorem one_class (cl : Nat → Nat) (n c : Nat) :
    gsum (fun x => ind (Nat.beq (cl x) c)) n * gsum (fun x => ind (Nat.beq (cl x) c)) n
      ≤ n + 2 * gsum (fun x => LibAccW66Cube.jj x (LibAccW66Cube.sameC cl x) n) n := by
  refine Nat.le_trans ?_ (LibAccW66Final.ordered_le cl n)
  rw [← LibAccW66Cube.gs_mulR]
  refine LibAccW66Cube.gs_le2 _ _ n (fun x _ => ?_)
  rw [← LibAccW66Cube.gs_mulL]
  exact LibAccW66Cube.gs_le2 _ _ n (fun y _ => pt_le (cl x) (cl y) c)

/-- **W66mix, few odd-weight wires.** -/
theorem w66one (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n c : Nat)
    (ha : ∀ g i, a g i < 6) (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = T y)
    (cl : Nat → Nat)
    (hT : ∀ x y β, x < y → y < n → LibAccW66Cube.sameC cl x y = true → Lf (Jb x y β) n T ≠ .z) :
    ∃ P, gsum (fun x => ind (Nat.beq (cl x) c)) n * gsum (fun x => ind (Nat.beq (cl x) c)) n ≤ n + 2 * P ∧
      P * P ≤ n * (2 * ((n + 1) * (48 * wiresM a r n))) :=
  ⟨gsum (fun x => LibAccW66Cube.jj x (LibAccW66Cube.sameC cl x) n) n, one_class cl n c,
    Nat.le_trans (LibAccW66Cube.step3 cl n) (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2
      (LibAccW66Cls.dist_bound T h a r n ha hC (LibAccW66Cube.sameC cl) hT)))⟩

end LibAccW66One

#print axioms LibAccW66One.pt_le
#print axioms LibAccW66One.one_class
#print axioms LibAccW66One.w66one
