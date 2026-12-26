/-
  lib/acc/AccBlockGen.lean — T46 shared library, P vs NP cell 5' (round 910, toward W65pand). **Block rule for any
  MOD_6 gate.** Take a gate y -> h (md 6 (sw a y n)) with any output function h and any weights, and four distinct
  inputs i, j1, j2, j3 < n whose weights lie in {1, 2, 4, 5}. On the 16 points that are 0 outside these four inputs
  (pt), the gate is never an exact block product x (y1 + y2 + y3) + (affine) (block_gen). Steps: the weighted sum at
  pt is the sum of the four weights switched on (sw_pt, from AccW3Pair.sw_upd); the output function agrees with the
  bit table hb (encode h) on Z_6 (hb_encode); then AccBlockRule.block13. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlockRule
namespace LibAccBlockGen
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (upd)
open LibAccLucasCoef (hb)
open LibAccBlockRule (f ok wt)
open LibAccFE1 (six_pos)

/-- The 6-bit table of an output function. -/
def encode (h : Nat → Bool) : Nat :=
  cond (h 0) 1 0 + cond (h 1) 2 0 + cond (h 2) 4 0 + cond (h 3) 8 0 + cond (h 4) 16 0 + cond (h 5) 32 0

theorem hb_encode (h : Nat → Bool) : ∀ v, v < 6 → hb (encode h) v = h v
  | 0, _ => by
    unfold encode; generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2; generalize h 3 = b3
    generalize h 4 = b4; generalize h 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | 1, _ => by
    unfold encode; generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2; generalize h 3 = b3
    generalize h 4 = b4; generalize h 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | 2, _ => by
    unfold encode; generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2; generalize h 3 = b3
    generalize h 4 = b4; generalize h 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | 3, _ => by
    unfold encode; generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2; generalize h 3 = b3
    generalize h 4 = b4; generalize h 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | 4, _ => by
    unfold encode; generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2; generalize h 3 = b3
    generalize h 4 = b4; generalize h 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | 5, _ => by
    unfold encode; generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2; generalize h 3 = b3
    generalize h 4 = b4; generalize h 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | k + 6, hk => absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 6 k))

theorem encode_lt (h : Nat → Bool) : encode h < 64 := by
  unfold encode; generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2; generalize h 3 = b3
  generalize h 4 = b4; generalize h 5 = b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- The 1 x 3 block test for any function of four bits (AccBlockRule.ok is the case g = f). -/
def okYG (g : Bool → Bool → Bool → Bool → Bool) (y1 y2 y3 : Bool) : Bool :=
  (xor (xor (g true y1 y2 y3) (g false y1 y2 y3)) (xor (xor y1 y2) y3)
    == xor (xor (g true false false false) (g false false false false)) (xor (xor false false) false)) &&
  (xor (xor (g false y1 y2 y3) (g false false false false))
     (xor (xor (y1 && xor (g false true false false) (g false false false false))
       (y2 && xor (g false false true false) (g false false false false)))
       (y3 && xor (g false false false true) (g false false false false))) == false)

def okG (g : Bool → Bool → Bool → Bool → Bool) : Bool :=
  okYG g false false false && okYG g false false true && okYG g false true false &&
  okYG g false true true && okYG g true false false && okYG g true false true &&
  okYG g true true false && okYG g true true true

theorem ok_eq (w0 w1 w2 w3 m : Nat) : ok w0 w1 w2 w3 m = okG (f w0 w1 w2 w3 m) := rfl

theorem okG_congr (g1 g2 : Bool → Bool → Bool → Bool → Bool) (h : ∀ x b1 b2 b3, g1 x b1 b2 b3 = g2 x b1 b2 b3) :
    okG g1 = okG g2 := by
  unfold okG okYG
  rw [h false false false false, h false false false true, h false false true false, h false false true true,
    h false true false false, h false true false true, h false true true false, h false true true true,
    h true false false false, h true false false true, h true false true false, h true false true true,
    h true true false false, h true true false true, h true true true false, h true true true true]

/-- The point that is x, b1, b2, b3 at i, j1, j2, j3 and 0 elsewhere. -/
def pt (i j1 j2 j3 : Nat) (x b1 b2 b3 : Bool) : Nat → Bool :=
  upd (upd (upd (upd (fun _ => false) i x) j1 b1) j2 b2) j3 b3

theorem sw_one (a : Nat → Nat) (y : Nat → Bool) (j : Nat) (b : Bool) (n : Nat) (hj : j < n) (hy : y j = false) :
    sw a (upd y j b) n = sw a y n + cond b (a j) 0 := by
  have e := LibAccW3Pair.sw_upd a y j b n hj
  rw [hy] at e
  exact e

theorem sw_zero (a : Nat → Nat) : ∀ n, sw a (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by
    show sw a (fun _ => false) n + 0 = 0
    rw [sw_zero a n]

theorem sw_pt (a : Nat → Nat) (n i j1 j2 j3 : Nat) (hi : i < n) (h1 : j1 < n) (h2 : j2 < n) (h3 : j3 < n)
    (e1 : j1 ≠ i) (e2 : j2 ≠ i) (e3 : j3 ≠ i) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1) (e23 : j3 ≠ j2)
    (x b1 b2 b3 : Bool) :
    sw a (pt i j1 j2 j3 x b1 b2 b3) n = cond x (a i) 0 + cond b1 (a j1) 0 + cond b2 (a j2) 0 + cond b3 (a j3) 0 := by
  unfold pt
  have z0 : sw a (upd (fun _ => false) i x) n = cond x (a i) 0 := by
    rw [sw_one a _ i x n hi rfl, sw_zero]; exact Nat.zero_add _
  have y1 : upd (fun _ => false) i x j1 = false := LibAccW3Pair.upd_off _ i j1 x e1
  have y2 : upd (upd (fun _ => false) i x) j1 b1 j2 = false := by
    rw [LibAccW3Pair.upd_off _ j1 j2 b1 e12]; exact LibAccW3Pair.upd_off _ i j2 x e2
  have y3 : upd (upd (upd (fun _ => false) i x) j1 b1) j2 b2 j3 = false := by
    rw [LibAccW3Pair.upd_off _ j2 j3 b2 e23, LibAccW3Pair.upd_off _ j1 j3 b1 e13]
    exact LibAccW3Pair.upd_off _ i j3 x e3
  rw [sw_one a _ j3 b3 n h3 y3, sw_one a _ j2 b2 n h2 y2, sw_one a _ j1 b1 n h1 y1, z0]

/-- **block_gen: no MOD_6 gate is an exact 1 x 3 block product on four inputs of weights in {1, 2, 4, 5}.** -/
theorem block_gen (h : Nat → Bool) (a : Nat → Nat) (n i j1 j2 j3 : Nat) (hi : i < n) (h1 : j1 < n) (h2 : j2 < n)
    (h3 : j3 < n) (e1 : j1 ≠ i) (e2 : j2 ≠ i) (e3 : j3 ≠ i) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1) (e23 : j3 ≠ j2)
    (k0 k1 k2 k3 : Nat) (c0 : k0 < 4) (c1 : k1 < 4) (c2 : k2 < 4) (c3 : k3 < 4)
    (w0 : a i = wt k0) (w1 : a j1 = wt k1) (w2 : a j2 = wt k2) (w3 : a j3 = wt k3) :
    okG (fun x b1 b2 b3 => h (md 6 (sw a (pt i j1 j2 j3 x b1 b2 b3) n))) = false := by
  have pw : ∀ x b1 b2 b3, h (md 6 (sw a (pt i j1 j2 j3 x b1 b2 b3) n))
      = f (wt k0) (wt k1) (wt k2) (wt k3) (encode h) x b1 b2 b3 := by
    intro x b1 b2 b3
    rw [sw_pt a n i j1 j2 j3 hi h1 h2 h3 e1 e2 e3 e12 e13 e23, w0, w1, w2, w3]
    unfold f
    exact (hb_encode h _ (LibMod.md_lt six_pos _)).symm
  rw [okG_congr _ _ pw, ← ok_eq]
  exact LibAccBlockRule.block13 k0 k1 k2 k3 (encode h) c0 c1 c2 c3 (encode_lt h)

end LibAccBlockGen

#print axioms LibAccBlockGen.encode
#print axioms LibAccBlockGen.hb_encode
#print axioms LibAccBlockGen.encode_lt
#print axioms LibAccBlockGen.okYG
#print axioms LibAccBlockGen.okG
#print axioms LibAccBlockGen.ok_eq
#print axioms LibAccBlockGen.okG_congr
#print axioms LibAccBlockGen.pt
#print axioms LibAccBlockGen.sw_one
#print axioms LibAccBlockGen.sw_zero
#print axioms LibAccBlockGen.sw_pt
#print axioms LibAccBlockGen.block_gen
