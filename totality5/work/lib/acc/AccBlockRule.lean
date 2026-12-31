/-
  lib/acc/AccBlockRule.lean — T46 shared library, P vs NP cell 5' (round 909, toward W65pand). **Block rule (1 x 3
  case).** A MOD_6 gate on one x-input and three y-inputs with weights in {1, 2, 4, 5} and any output table
  h : Z_6 -> Bool (encoded as the 64 bit patterns m < 64, value hb m v) is never an exact block product
  x * (y1 + y2 + y3) + (affine): its x-derivative is never c + y1 + y2 + y3 while its x = 0 part is affine (block13).
  So one gate cannot carry the three cross pairs (x, y1), (x, y2), (x, y3) without creating a term of degree >= 3 or a
  same-side pair; the 1 x 2 and 2 x 2 blocks do occur (search in work/certs/b2m3/blockgate.py). Proof: a finite
  check by decide (4^4 weight choices times 64 tables), turned into a universal statement by any_false.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW3Pair
namespace LibAccBlockRule
set_option autoImplicit false
open LibMod (md)
open LibAccLucasCoef (hb)

/-- Gate value with weights w0 (on x) and w1, w2, w3 (on y1, y2, y3) and table m. -/
def f (w0 w1 w2 w3 m : Nat) (x y1 y2 y3 : Bool) : Bool :=
  hb m (md 6 (cond x w0 0 + cond y1 w1 0 + cond y2 w2 0 + cond y3 w3 0))

/-- At one y: the x-derivative minus (y1 + y2 + y3) equals its value at y = 0, and the x = 0 part is affine there. -/
def okY (w0 w1 w2 w3 m : Nat) (y1 y2 y3 : Bool) : Bool :=
  let f0 := f w0 w1 w2 w3 m false
  let f1 := f w0 w1 w2 w3 m true
  let d := fun a b c => xor (xor (f1 a b c) (f0 a b c)) (xor (xor a b) c)
  (d y1 y2 y3 == d false false false) &&
  (xor (xor (f0 y1 y2 y3) (f0 false false false))
     (xor (xor (y1 && xor (f0 true false false) (f0 false false false)) (y2 && xor (f0 false true false) (f0 false false false)))
       (y3 && xor (f0 false false true) (f0 false false false))) == false)

/-- The gate is an exact 1 x 3 block product x (y1 + y2 + y3) + (affine). -/
def ok (w0 w1 w2 w3 m : Nat) : Bool :=
  okY w0 w1 w2 w3 m false false false && okY w0 w1 w2 w3 m false false true && okY w0 w1 w2 w3 m false true false &&
  okY w0 w1 w2 w3 m false true true && okY w0 w1 w2 w3 m true false false && okY w0 w1 w2 w3 m true false true &&
  okY w0 w1 w2 w3 m true true false && okY w0 w1 w2 w3 m true true true

/-- The four nonzero weights that are not 3. -/
def wt : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | _ => 5

/-- Disjunction of g k over k < n. -/
def anyN (g : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => anyN g k || g k

theorem or_false_l {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a
  · rfl
  · exact absurd h (fun e => Bool.noConfusion e)

theorem or_false_r {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a
  · exact h
  · exact absurd h (fun e => Bool.noConfusion e)

theorem any_false (g : Nat → Bool) : ∀ n, anyN g n = false → ∀ k, k < n → g k = false
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk =>
    match Nat.lt_or_ge k n with
    | Or.inl l => any_false g n (or_false_l h) k l
    | Or.inr ge =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) ge
      e ▸ or_false_r h

def all3 : Bool :=
  anyN (fun k0 => anyN (fun k1 => anyN (fun k2 => anyN (fun k3 =>
    anyN (fun m => ok (wt k0) (wt k1) (wt k2) (wt k3) m) 64) 4) 4) 4) 4

set_option maxHeartbeats 4000000 in
theorem all3_false : all3 = false := by decide

/-- **block13: no MOD_6 gate with weights in {1, 2, 4, 5} is an exact 1 x 3 block product.** -/
theorem block13 (k0 k1 k2 k3 m : Nat) (h0 : k0 < 4) (h1 : k1 < 4) (h2 : k2 < 4) (h3 : k3 < 4) (hm : m < 64) :
    ok (wt k0) (wt k1) (wt k2) (wt k3) m = false :=
  any_false _ 64 (any_false _ 4 (any_false _ 4 (any_false _ 4 (any_false _ 4 all3_false k0 h0) k1 h1) k2 h2) k3 h3) m hm

end LibAccBlockRule

#print axioms LibAccBlockRule.f
#print axioms LibAccBlockRule.okY
#print axioms LibAccBlockRule.ok
#print axioms LibAccBlockRule.wt
#print axioms LibAccBlockRule.anyN
#print axioms LibAccBlockRule.or_false_l
#print axioms LibAccBlockRule.or_false_r
#print axioms LibAccBlockRule.any_false
#print axioms LibAccBlockRule.all3
#print axioms LibAccBlockRule.all3_false
#print axioms LibAccBlockRule.block13
