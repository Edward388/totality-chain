/-
  lib/acc/AccB2Mix6.lean — T46 shared library, P vs NP cell 5' (round 898). **A 13-wire mixed-weight circuit for the
  second count bit of 6 inputs.** Four MOD_6 gates with weight rows [5,1,0,1,5,1], [0,4,1,4,0,0], [4,0,5,0,4,0],
  [0,0,4,0,0,4] and output tables H (found by the local search work/certs/b2m3/b2mixls.py, solved by
  b2mix6_h.py), XORed, compute b2f (cntB y 6) for every input (b2mix6, all 64 cases by rfl); the rows have 13 nonzero
  weights (wires13). The exhaustive 0/1-weight minimum at n = 6 is 15 wires (round 713), so mixed weights are strictly
  cheaper here. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPropNorm
namespace LibAccB2Mix6
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)

def A : Nat → Nat → Nat
  | 0 => fun e => match e with | 0 => 5 | 1 => 1 | 3 => 1 | 4 => 5 | 5 => 1 | _ => 0
  | 1 => fun e => match e with | 1 => 4 | 2 => 1 | 3 => 4 | _ => 0
  | 2 => fun e => match e with | 0 => 4 | 2 => 5 | 4 => 4 | _ => 0
  | 3 => fun e => match e with | 2 => 4 | 5 => 4 | _ => 0
  | _ => fun _ => 0

def tb (b0 b1 b2 b3 b4 b5 : Bool) : Nat → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => false

def H : Nat → Nat → Bool
  | 0 => tb false true true false true false
  | 1 => tb true false true false false false
  | 2 => tb false false false true false false
  | 3 => tb true false false false false false
  | _ => fun _ => false

def yv (b0 b1 b2 b3 b4 b5 : Bool) : Nat → Bool := tb b0 b1 b2 b3 b4 b5

theorem core (b0 b1 b2 b3 b4 b5 : Bool) :
    xsF (fun g y => H g (md 6 (sw (A g) y 6))) 4 (yv b0 b1 b2 b3 b4 b5) = b2f (cntB (yv b0 b1 b2 b3 b4 b5) 6) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem cntB_congr (x y : Nat → Bool) : ∀ n, (∀ k, k < n → x k = y k) → cntB x n = cntB y n
  | 0, _ => rfl
  | n + 1, h => by
    show cntB x n + cond (x n) 1 0 = cntB y n + cond (y n) 1 0
    rw [cntB_congr x y n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem agree (y : Nat → Bool) : ∀ k, k < 6 → y k = yv (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) k
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
  | k + 6, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k))

/-- **b2mix6.** -/
theorem b2mix6 (y : Nat → Bool) : xsF (fun g y => H g (md 6 (sw (A g) y 6))) 4 y = b2f (cntB y 6) := by
  have e1 : xsF (fun g y => H g (md 6 (sw (A g) y 6))) 4 y
      = xsF (fun g y => H g (md 6 (sw (A g) y 6))) 4 (yv (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)) :=
    LibAccFE7.xsF_congr_lt _ _ _ _ 4 (fun g _ => by
      show H g (md 6 (sw (A g) y 6)) = H g (md 6 (sw (A g) (yv (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)) 6))
      rw [sw_congr (A g) y _ 6 (agree y)])
  rw [e1, core, cntB_congr y _ 6 (agree y)]

/-- **wires13.** -/
theorem wires13 : LibAccW65Stmt.wiresM A 4 6 = 13 := rfl

theorem mixw : LibAccW65Stmt.mixW A := fun g e => by
  match g, e with
  | 0, 0 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | 0, 1 => exact Or.inr (Or.inl rfl)
  | 0, 2 => exact Or.inl rfl
  | 0, 3 => exact Or.inr (Or.inl rfl)
  | 0, 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | 0, 5 => exact Or.inr (Or.inl rfl)
  | 0, _ + 6 => exact Or.inl rfl
  | 1, 0 => exact Or.inl rfl
  | 1, 1 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 1, 2 => exact Or.inr (Or.inl rfl)
  | 1, 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 1, _ + 4 => exact Or.inl rfl
  | 2, 0 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 2, 1 => exact Or.inl rfl
  | 2, 2 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | 2, 3 => exact Or.inl rfl
  | 2, 4 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 2, _ + 5 => exact Or.inl rfl
  | 3, 0 => exact Or.inl rfl
  | 3, 1 => exact Or.inl rfl
  | 3, 2 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 3, 3 => exact Or.inl rfl
  | 3, 4 => exact Or.inl rfl
  | 3, 5 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 3, _ + 6 => exact Or.inl rfl
  | _ + 4, _ => exact Or.inl rfl

end LibAccB2Mix6

#print axioms LibAccB2Mix6.A
#print axioms LibAccB2Mix6.tb
#print axioms LibAccB2Mix6.H
#print axioms LibAccB2Mix6.yv
#print axioms LibAccB2Mix6.core
#print axioms LibAccB2Mix6.cntB_congr
#print axioms LibAccB2Mix6.agree
#print axioms LibAccB2Mix6.b2mix6
#print axioms LibAccB2Mix6.wires13
#print axioms LibAccB2Mix6.mixw
