/-
  hodge/RowEval.lean — T41 (goal G865g, tool): the row facts used by FamBridge.fam_counts without evaluating any
  dot product: for a list xs and any g, dot (map g xs) (ev xs y) = (count of y in xs)·g(y). So the finite row check of
  hodge/FamInst<p> (|C|·|xs|² products, the part that ran out of memory at p = 197) reduces to a count check on xs
  (|xs|² comparisons).
    beq_comm, dot_ev, row_of_cnt, last_of_cnt, all_mem, cntChk, hrow_of, hl_of
  Lean 4 core plus hodge/FamBridge.
-/
import hodge.FamBridge

namespace RowEval
open LibInt MailletLin MailletBridge FamBridge

theorem beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases h : Nat.beq a b with
  | true => rw [MailletLin.beq_eq a b h, MailletBridge.beq_refl]
  | false =>
    cases h' : Nat.beq b a with
    | true => rw [MailletLin.beq_eq b a h', MailletBridge.beq_refl] at h; exact Bool.noConfusion h
    | false => rfl

theorem dot_ev (g : Nat → Int) (y : Nat) : ∀ xs : List Nat, dot (xs.map g) (ev xs y) = (cnt y xs : Int) * g y
  | [] => by show (0 : Int) = 0 * g y; lib_int
  | x :: l => by
    have ih := dot_ev g y l
    show g x * ind (Nat.beq x y) + dot (l.map g) (ev l y) = ((cond (Nat.beq y x) 1 0 + cnt y l : Nat) : Int) * g y
    rw [beq_comm y x]
    cases h : Nat.beq x y with
    | true =>
      rw [ih, MailletLin.beq_eq x y h]
      show g y * 1 + (cnt y l : Int) * g y = (1 + (cnt y l : Int)) * g y
      lib_int
    | false =>
      rw [ih]
      show g x * 0 + (cnt y l : Int) * g y = (0 + (cnt y l : Int)) * g y
      lib_int

theorem row_of_cnt (M t : Nat) (xs : List Nat) (y : Nat) (h : cnt y xs = 1) :
    dot (rowA M t xs) (ev xs y) = 2 * (((t * y) % M : Nat) : Int) - (M : Int) := by
  show dot (xs.map (fun x => 2 * (((t * x) % M : Nat) : Int) - (M : Int))) (ev xs y) = _
  rw [dot_ev, h]
  show (1 : Int) * (2 * (((t * y) % M : Nat) : Int) - (M : Int)) = _
  lib_int

theorem last_of_cnt (M t : Nat) (xs : List Nat) (y : Nat) (h : cnt y xs = 0) : dot (rowA M t xs) (ev xs y) = 0 := by
  show dot (xs.map (fun x => 2 * (((t * x) % M : Nat) : Int) - (M : Int))) (ev xs y) = _
  rw [dot_ev, h]
  show (0 : Int) * (2 * (((t * y) % M : Nat) : Int) - (M : Int)) = 0
  lib_int

theorem all_mem {α : Type} (P : α → Bool) : ∀ (l : List α) (x : α), l.all P = true → x ∈ l → P x = true
  | [], _, _, h => nomatch h
  | y :: l, x, h, hx => by
    have h1 : P y = true := MailletBridge.and_true_left h
    have h2 : l.all P = true := MailletBridge.and_true_right h
    cases hx with
    | head => exact h1
    | tail _ hx' => exact all_mem P l x h2 hx'

/-- every element of xs occurs exactly once -/
def cntChk (xs : List Nat) : Bool := xs.all (fun y => Nat.beq (cnt y xs) 1)

/-- **The row facts of fam_counts from the count check.** -/
theorem hrow_of (M : Nat) (xs C : List Nat) (hc : cntChk xs = true) :
    ∀ t, t ∈ C → ∀ y, y ∈ xs → dot (rowA M t xs) (ev xs y) = 2 * (((t * y) % M : Nat) : Int) - (M : Int) :=
  fun t _ y hy => row_of_cnt M t xs y (MailletLin.beq_eq _ _ (all_mem _ xs y hc hy))

theorem hl_of (M ℓ : Nat) (xs C : List Nat) (h0 : Nat.beq (cnt ℓ xs) 0 = true) :
    ∀ t, t ∈ C → dot (rowA M t xs) (ev xs ℓ) = 0 :=
  fun t _ => last_of_cnt M t xs ℓ (MailletLin.beq_eq _ _ h0)

end RowEval

#print axioms RowEval.beq_comm
#print axioms RowEval.dot_ev
#print axioms RowEval.row_of_cnt
#print axioms RowEval.last_of_cnt
#print axioms RowEval.all_mem
#print axioms RowEval.hrow_of
#print axioms RowEval.hl_of
