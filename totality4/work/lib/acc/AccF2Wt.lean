/-
  lib/acc/AccF2Wt.lean — T46 shared library, P vs NP cell 5' (round 685). **Weights of sums of 0/1 lists.** For 0/1
  lists x, y (zipped), cnt (x xor y) + 2 cnt (x and y) = cnt x + cnt y (wt_xor). Hence if x, y and x xor y all have
  weight divisible by 4, then x and y meet in an even number of places (even_meet): a binary code all of whose words
  have weight divisible by 4 is self-orthogonal. Step 686 of the round-683 plan (zero-sum blocks of size not 0 mod 4).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6
namespace LibAccF2Wt
set_option autoImplicit false
open LibAccEisRun (cnt)
open LibMod (md)

def xorL : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: x, b :: y => xor a b :: xorL x y

def andL : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: x, b :: y => (a && b) :: andL x y

theorem wt_xor : ∀ (x y : List Bool), x.length = y.length → cnt (xorL x y) + 2 * cnt (andL x y) = cnt x + cnt y
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | a :: x, b :: y, h => by
    have ih := wt_xor x y (Nat.succ.inj h)
    show cond (xor a b) 1 0 + cnt (xorL x y) + 2 * (cond (a && b) 1 0 + cnt (andL x y))
      = cond a 1 0 + cnt x + (cond b 1 0 + cnt y)
    have e : cond (xor a b) 1 0 + 2 * cond (a && b) 1 0 = cond a 1 0 + cond b 1 0 := by
      cases a <;> cases b <;> rfl
    generalize cnt (xorL x y) = X at ih ⊢
    generalize cnt (andL x y) = A at ih ⊢
    generalize cnt x = P at ih ⊢
    generalize cnt y = Q at ih ⊢
    generalize cond (xor a b) 1 0 = u at e ⊢
    generalize cond (a && b) 1 0 = v at e ⊢
    generalize cond a 1 0 = p at e ⊢
    generalize cond b 1 0 = q at e ⊢
    rw [show u + X + 2 * (v + A) = (u + 2 * v) + (X + 2 * A) by lib_nat, e, ih]; lib_nat

/-- **x, y, x xor y of weight 0 mod 4 meet evenly.** -/
theorem even_meet (x y : List Bool) (hl : x.length = y.length) (hx : md 4 (cnt x) = 0) (hy : md 4 (cnt y) = 0)
    (hxy : md 4 (cnt (xorL x y)) = 0) : md 2 (cnt (andL x y)) = 0 := by
  have h4 : (0 : Nat) < 4 := by decide
  have w := wt_xor x y hl
  have sx := LibMod.spec 4 (cnt x)
  have sy := LibMod.spec 4 (cnt y)
  have sz := LibMod.spec 4 (cnt (xorL x y))
  rw [hx, Nat.add_zero] at sx
  rw [hy, Nat.add_zero] at sy
  rw [hxy, Nat.add_zero] at sz
  generalize cnt (andL x y) = A at w ⊢
  generalize LibMod.dv 4 (cnt x) = a at sx
  generalize LibMod.dv 4 (cnt y) = b at sy
  generalize LibMod.dv 4 (cnt (xorL x y)) = c at sz
  rw [sx, sy, sz] at w
  have h1 : md 4 (2 * A) = 0 := by
    have e := congrArg (md 4) w
    rw [show 4 * c + 2 * A = 2 * A + 4 * c by lib_nat, LibMod.md_add_mul h4,
      show 4 * a + 4 * b = 0 + 4 * (a + b) by lib_nat, LibMod.md_add_mul h4] at e
    exact e
  have hs := LibMod.spec 2 A
  have hr := LibMod.md_lt (Nat.succ_pos 1) A
  generalize LibMod.dv 2 A = q at hs
  generalize md 2 A = r at hs hr ⊢
  rw [hs, show 2 * (2 * q + r) = 2 * r + 4 * q by lib_nat, LibMod.md_add_mul h4] at h1
  match r, hr with
  | 0, _ => rfl
  | 1, _ =>
    have e2 : md 4 (2 * 1) = 2 := (LibMod.md_unique (q := 0) (show 2 < 4 by decide) (by lib_nat)).1
    rw [e2] at h1; exact Nat.noConfusion h1
  | k + 2, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 k))

end LibAccF2Wt

#print axioms LibAccF2Wt.xorL
#print axioms LibAccF2Wt.andL
#print axioms LibAccF2Wt.wt_xor
#print axioms LibAccF2Wt.even_meet
