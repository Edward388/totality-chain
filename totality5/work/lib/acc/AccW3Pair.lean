/-
  lib/acc/AccW3Pair.lean — T46 shared library, P vs NP cell 5' (round 903, toward W65any). **Two weight-3 inputs of a
  MOD_6 gate have pair coefficient 0.** Setting one input changes a weighted sum by its weight (sw_upd). If a i = 3 and
  a j = 3 (i, j < n distinct), the gate y -> h (md 6 (sw a y n)) takes the same value when (y i, y j) = (1, 1) as at
  (0, 0) (3 + 3 = 6), and the same at (1, 0) as at (0, 1), so its second difference in (i, j) vanishes (w3_pair).
  Hence only pairs meeting a weight in {1, 2, 4, 5} of the gate can carry the pair coefficient of the second count
  bit; pairs inside the weight-3 part are won by nobody in that gate. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Mix6
namespace LibAccW3Pair
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw beq_ne)
open LibAccSubXor (upd)
open LibAccFE1 (six_pos)

theorem upd_at (y : Nat → Bool) (i : Nat) (b : Bool) : upd y i b i = b := by
  show cond (Nat.beq i i) b (y i) = b
  rw [LibMod.beq_self]; rfl

theorem upd_off (y : Nat → Bool) (i k : Nat) (b : Bool) (h : k ≠ i) : upd y i b k = y k := by
  show cond (Nat.beq k i) b (y k) = y k
  rw [beq_ne h]; rfl

/-- **sw_upd.** -/
theorem sw_upd (a : Nat → Nat) (y : Nat → Bool) (i : Nat) (b : Bool) :
    ∀ n, i < n → sw a (upd y i b) n + cond (y i) (a i) 0 = sw a y n + cond b (a i) 0
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    show sw a (upd y i b) n + cond (upd y i b n) (a n) 0 + cond (y i) (a i) 0
      = sw a y n + cond (y n) (a n) 0 + cond b (a i) 0
    match Nat.decEq n i with
    | isTrue e =>
      subst e
      rw [upd_at]
      have hs : sw a (upd y n b) n = sw a y n :=
        LibAccMod2Affine.sw_congr a _ _ n (fun k hk => upd_off y n k b (Nat.ne_of_lt hk))
      rw [hs]
      show sw a y n + cond b (a n) 0 + cond (y n) (a n) 0 = sw a y n + cond (y n) (a n) 0 + cond b (a n) 0
      generalize cond b (a n) 0 = p; generalize cond (y n) (a n) 0 = q; lib_nat
    | isFalse ne =>
      have hi : i < n := match Nat.lt_or_ge i n with
        | Or.inl l => l
        | Or.inr g => absurd (Nat.le_antisymm (Nat.le_of_lt_succ h) g).symm ne
      rw [upd_off y i n b ne]
      have ih := sw_upd a y i b n hi
      generalize sw a (upd y i b) n = A at ih ⊢
      generalize cond (y i) (a i) 0 = q at ih ⊢
      generalize cond b (a i) 0 = p at ih ⊢
      generalize cond (y n) (a n) 0 = t
      rw [show A + t + q = (A + q) + t by lib_nat, ih]; lib_nat

/-- Values of the gate at the four settings of (y i, y j), the rest as in y. -/
def gv (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (y : Nat → Bool) (i j : Nat) (bi bj : Bool) : Bool :=
  h (md 6 (sw a (upd (upd y i bi) j bj) n))

theorem sw2 (a : Nat → Nat) (y : Nat → Bool) (i j n : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) (bi bj : Bool) :
    sw a (upd (upd y i bi) j bj) n = sw a (upd (upd y i false) j false) n + cond bi (a i) 0 + cond bj (a j) 0 := by
  have e1 := sw_upd a (upd y i bi) j bj n hj
  have e2 := sw_upd a (upd y i bi) j false n hj
  have e3 := sw_upd a y i bi n hi
  have e4 := sw_upd a y i false n hi
  have e5 := sw_upd a (upd y i false) j false n hj
  have e6 := sw_upd a (upd y i false) j false n hj
  have k1 : upd y i bi j = y j := upd_off y i j bi (fun e => hij e.symm)
  have k2 : upd y i false j = y j := upd_off y i j false (fun e => hij e.symm)
  rw [k1] at e1 e2
  rw [k2] at e5
  -- e1: S(bi,bj) + c(yj) = S(bi,yj-state) + c(bj); e2: S(bi,false) + c(yj) = sw(upd y i bi) + 0
  have f1 : sw a (upd (upd y i bi) j bj) n + cond (y j) (a j) 0 = sw a (upd y i bi) n + cond bj (a j) 0 := e1
  have f2 : sw a (upd (upd y i bi) j false) n + cond (y j) (a j) 0 = sw a (upd y i bi) n + 0 := e2
  have f3 : sw a (upd (upd y i false) j false) n + cond (y j) (a j) 0 = sw a (upd y i false) n + 0 := e5
  have f4 : sw a (upd y i bi) n + cond (y i) (a i) 0 = sw a y n + cond bi (a i) 0 := e3
  have f5 : sw a (upd y i false) n + cond (y i) (a i) 0 = sw a y n + 0 := e4
  clear e1 e2 e3 e4 e5 e6 f2
  generalize sw a (upd (upd y i bi) j bj) n = S at f1 ⊢
  generalize sw a (upd (upd y i false) j false) n = Z at f3 ⊢
  generalize sw a (upd y i bi) n = U at f1 f4
  generalize sw a (upd y i false) n = V at f3 f5
  generalize sw a y n = Y at f4 f5
  generalize cond (y j) (a j) 0 = cj at f1 f3
  generalize cond (y i) (a i) 0 = ci at f4 f5
  generalize cond bi (a i) 0 = p at f4 ⊢
  generalize cond bj (a j) 0 = q at f1 ⊢
  -- S + cj = U + q, Z + cj = V, U + ci = Y + p, V + ci = Y
  rw [Nat.add_zero] at f3 f5
  have l : S + cj + ci = Y + p + q := by rw [f1, show U + q + ci = U + ci + q by lib_nat, f4]
  have r : Z + cj + ci + p + q = Y + p + q := by rw [f3, f5]
  have g : S + cj + ci = Z + cj + ci + p + q := l.trans r.symm
  exact LibAccBMod.add_cancel_r (c := cj + ci) (by rw [show S + (cj + ci) = S + cj + ci by lib_nat, g]; lib_nat)

/-- **w3_pair: two weight-3 inputs have pair coefficient 0.** -/
theorem w3_pair (h : Nat → Bool) (a : Nat → Nat) (y : Nat → Bool) (i j n : Nat) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (ha : a i = 3) (hb : a j = 3) :
    xor (xor (gv h a n y i j true true) (gv h a n y i j true false))
      (xor (gv h a n y i j false true) (gv h a n y i j false false)) = false := by
  unfold gv
  rw [sw2 a y i j n hi hj hij true true, sw2 a y i j n hi hj hij true false, sw2 a y i j n hi hj hij false true, ha, hb]
  generalize sw a (upd (upd y i false) j false) n = Z
  have e6 : md 6 (Z + cond true 3 0 + cond true 3 0) = md 6 Z := by
    show md 6 (Z + 3 + 3) = md 6 Z
    rw [show Z + 3 + 3 = Z + 6 * 1 by lib_nat, LibMod.md_add_mul six_pos]
  have e3 : md 6 (Z + cond true 3 0 + cond false 3 0) = md 6 (Z + cond false 3 0 + cond true 3 0) := by
    show md 6 (Z + 3 + 0) = md 6 (Z + 0 + 3)
    rw [show Z + 3 + 0 = Z + 0 + 3 by lib_nat]
  rw [e6, e3]
  cases h (md 6 Z) <;> cases h (md 6 (Z + cond false 3 0 + cond true 3 0)) <;> rfl

end LibAccW3Pair

#print axioms LibAccW3Pair.upd_at
#print axioms LibAccW3Pair.upd_off
#print axioms LibAccW3Pair.sw_upd
#print axioms LibAccW3Pair.gv
#print axioms LibAccW3Pair.sw2
#print axioms LibAccW3Pair.w3_pair
