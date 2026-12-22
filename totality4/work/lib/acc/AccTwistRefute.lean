/-
  lib/acc/AccTwistRefute.lean — T46 shared library, P vs NP cell 5' (round 72): a counterexample to the
  shared-variable direct sum twist_ds with pairwise distinct copies. g2 x = x0 ∧ x1 (two leaves); its t shifted
  copies g2(x_i, x_{i+1}) (i < t) are distinct, yet their AND is the AND of x_0 … x_t (tw_shift), which one AND
  gate computes with t + 1 leaves (lv_andV) — not 2t. So "L(tw g ps) ≥ |ps|·L(g)/c" fails for c < 2 on distinct
  copies, and in general AND-closed g collapses; what would rescue it is a lower bound for the twisted AND itself.
    g2, shifts, andV, prodV        the example
    tw_shift, ev_andV, lv_andV     the collapse
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTwistSym
import lib.acc.AccMagDnf2

namespace LibAccTwistRefute
open LibAccTwistSym LibAccMagLocal LibAccMagDnf2

def g2 (x : Nat → Bool) : Bool := x 0 && x 1

def shifts : Nat → List (Nat → Nat)
  | 0 => []
  | i + 1 => (fun j => j + i) :: shifts i

/-- x 0 ∧ … ∧ x (k−1). -/
def prodV (x : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => x k && prodV x k

theorem prod_succ (x : Nat → Bool) (t : Nat) : (x t && prodV x (t + 1)) = prodV x (t + 1) := by
  show (x t && (x t && prodV x t)) = (x t && prodV x t)
  cases x t <;> rfl

theorem tw_shift (x : Nat → Bool) : ∀ t, tw g2 (shifts (t + 1)) x = prodV x (t + 2)
  | 0 => by
    show ((x 0 && x 1) && true) = (x 1 && (x 0 && true))
    cases x 0 <;> cases x 1 <;> rfl
  | t + 1 => by
    show ((x (0 + (t + 1)) && x (1 + (t + 1))) && tw g2 (shifts (t + 1)) x) = (x (t + 2) && prodV x (t + 2))
    have e1 : 1 + (t + 1) = t + 2 := by lib_nat
    rw [Nat.zero_add, e1, tw_shift x t]
    show ((x (t + 1) && x (t + 2)) && prodV x (t + 2)) = (x (t + 2) && prodV x (t + 2))
    rw [← prod_succ x (t + 1)]
    cases x (t + 1) <;> cases x (t + 2) <;> rfl

def andV : Nat → OFL
  | 0 => .nil
  | k + 1 => .cons (.var k) (andV k)

theorem ev_andV (O : List Bool → Bool) (x : Nat → Bool) : ∀ k, allO O x (andV k) = prodV x k
  | 0 => rfl
  | k + 1 => by
    show (x k && allO O x (andV k)) = (x k && prodV x k)
    rw [ev_andV O x k]

theorem lv_andV : ∀ k, lvOL (andV k) = k
  | 0 => rfl
  | k + 1 => by
    show 1 + lvOL (andV k) = k + 1
    rw [lv_andV k, Nat.add_comm]

/-- **The collapse.** The AND of the t + 1 shifted copies of g2 is computed by one AND gate with t + 2 leaves. -/
theorem tw_collapse (O : List Bool → Bool) (t : Nat) :
    (∀ x, evO O x (.andG (andV (t + 2))) = tw g2 (shifts (t + 1)) x) ∧ lvO (.andG (andV (t + 2))) = t + 2 :=
  ⟨fun x => by
    show allO O x (andV (t + 2)) = _
    rw [ev_andV, tw_shift], lv_andV (t + 2)⟩

end LibAccTwistRefute

#print axioms LibAccTwistRefute.prod_succ
#print axioms LibAccTwistRefute.tw_shift
#print axioms LibAccTwistRefute.ev_andV
#print axioms LibAccTwistRefute.lv_andV
#print axioms LibAccTwistRefute.tw_collapse
