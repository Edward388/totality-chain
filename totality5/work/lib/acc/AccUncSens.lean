/-
  lib/acc/AccUncSens.lean — T46 shared library, P vs NP cell 5' (round 1201, wall W66beta, beta = 1 branch).
  uncov_sens: a depth-2 circuit of standard MOD_6 gates with top alpha(c mod 3) xor [c odd] computing the second count
  bit e2 on inputs of length n; for every pair i /= j that no gate reads together and every input x, flipping x_i (or
  x_j) on the square through x changes the gate count mod 3. Combines AccSqAdd.sq_add, AccW66Pair.w66pair and the
  second difference of e2 (e2_sq: C(w+2,2) + C(w,2) is odd).
    len_setB, cnt_set.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSqAdd
namespace LibAccUncSens
open LibAccB2Walsh (par par_add cntB)
open LibAccXm6W (cntGW)
open LibAccXm6Sep (ch2)
open LibAccE2Polar (e2)
open LibAccW66Pair (topB w66pair)
open LibAccSqAdd (setB setB_comm noPair sq_add)
open LibMod (md)

theorem len_setB : ∀ (x : List Bool) (i : Nat) (a : Bool), (setB x i a).length = x.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: x, k + 1, a => by show (setB x k a).length + 1 = x.length + 1; rw [len_setB x k a]

theorem cnt_set : ∀ (x : List Bool) (i : Nat), i < x.length →
    cntB (setB x i true) = cntB (setB x i false) + 1
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, 0, _ => rfl
  | b :: x, k + 1, h => by
    show cond b (cntB (setB x k true) + 1) (cntB (setB x k true)) =
      cond b (cntB (setB x k false) + 1) (cntB (setB x k false)) + 1
    rw [cnt_set x k (Nat.le_of_succ_le_succ h)]
    cases b <;> rfl

theorem e2_sq (w : Nat) : xor (xor (par (ch2 w)) (par (ch2 (w + 1)))) (xor (par (ch2 (w + 1))) (par (ch2 (w + 2)))) = true := by
  show xor (xor (par (ch2 w)) (par (ch2 w + w))) (xor (par (ch2 w + w)) (par (ch2 w + w + (w + 1)))) = true
  rw [par_add (ch2 w + w) (w + 1), par_add (ch2 w) w]
  show xor (xor (par (ch2 w)) (xor (par (ch2 w)) (par w))) (xor (xor (par (ch2 w)) (par w))
    (xor (xor (par (ch2 w)) (par w)) (!par w))) = true
  generalize par (ch2 w) = q
  generalize par w = r
  cases q <;> cases r <;> rfl

/-- **uncov_sens.** A depth-2 circuit of standard MOD_6 gates G with a beta = 1 top topB alpha computing the second
    count bit on inputs of length n: for every pair i /= j of positions that no gate reads together and every input x,
    the gate count mod 3 changes when x_i or x_j is flipped (on the square through x). -/
theorem uncov_sens (n : Nat) (G : List (List Nat × Nat)) (α : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → topB α (cntGW G x) = e2 x)
    (i j : Nat) (hij : i ≠ j) (hi : i < n) (hj : j < n) (hnp : noPair i j G) (x : List Bool) (hx : x.length = n) :
    md 3 (cntGW G (setB (setB x i true) j false)) ≠ md 3 (cntGW G (setB (setB x i false) j false)) ∧
    md 3 (cntGW G (setB (setB x i false) j true)) ≠ md 3 (cntGW G (setB (setB x i false) j false)) := by
  have L : ∀ a b, (setB (setB x i a) j b).length = n := fun a b => by rw [len_setB, len_setB, hx]
  have hi' : ∀ b, i < (setB x j b).length := fun b => by rw [len_setB, hx]; exact hi
  have hj' : ∀ a, j < (setB x i a).length := fun a => by rw [len_setB, hx]; exact hj
  have c10 : cntB (setB (setB x i true) j false) = cntB (setB (setB x i false) j false) + 1 := by
    rw [setB_comm x i j true false hij, setB_comm x i j false false hij]
    exact cnt_set _ i (hi' false)
  have c01 : cntB (setB (setB x i false) j true) = cntB (setB (setB x i false) j false) + 1 :=
    cnt_set _ j (hj' false)
  have c11 : cntB (setB (setB x i true) j true) = cntB (setB (setB x i false) j false) + 2 := by
    rw [cnt_set _ j (hj' true), setB_comm x i j true false hij, setB_comm x i j false false hij,
      cnt_set _ i (hi' false)]
  apply w66pair α _ _ _ _ (sq_add i j hij x G hnp)
  rw [hc _ (L false false), hc _ (L true false), hc _ (L false true), hc _ (L true true)]
  show xor (xor (par (ch2 (cntB (setB (setB x i false) j false)))) (par (ch2 (cntB (setB (setB x i true) j false)))))
    (xor (par (ch2 (cntB (setB (setB x i false) j true)))) (par (ch2 (cntB (setB (setB x i true) j true))))) = true
  rw [c10, c01, c11]
  exact e2_sq _

end LibAccUncSens

#print axioms LibAccUncSens.uncov_sens
#print axioms LibAccUncSens.e2_sq
#print axioms LibAccUncSens.cnt_set
#print axioms LibAccUncSens.len_setB
