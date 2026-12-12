/-
  hodge/SplitFalse.lean — T41 cycle 883 (goal G587): a general decomposability criterion and the decomposable
  members of the q = 4 orbit family. For any m and any character c:
    split_false   if c is obtained by distributing its entries into two nonempty balanced characters A, B
                  (in the order of `splits`), then indec m c = false.
  For QFam with q = 4 ([a + i·k (i < 4)] ⊔ [4k − 4a] at m = 4k), computation for k < 40 gives
    decomposable  ⇔  k = 2a  ∨  k = 3a  ∨  2k = 3a,
  and the three decompositions are proved here (with a = b, k as stated):
    k = 2b (m = 8b):   {7b, b} ⊔ {5b, 3b, 4b}
    k = 3b (m = 12b):  {10b, 7b, b} ⊔ {4b, 8b}
    k = 3b, a = 2b:    {11b, 5b, 2b} ⊔ {8b, 4b}

  Lean 4 core plus hodge/Indecomp (splits, indec), hodge/PairBal, hodge/Triple, hodge/BalAppend, hodge/GcdHand.
-/
import hodge.HalfIndecIff
import hodge.BalAppend
import hodge.IndecPerm
import hodge.QFam

namespace SplitFalse
open Indecomp PairBal GcdHand BalAppend PermSum

theorem mem_app_left {α : Type} (y : α) : ∀ (l r : List α), y ∈ l → y ∈ l ++ r
  | [], _, h => nomatch h
  | _ :: l, r, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_left y l r h')

theorem mem_app_right {α : Type} (y : α) : ∀ (l r : List α), y ∈ r → y ∈ l ++ r
  | [], _, h => h
  | _ :: l, r, h => List.Mem.tail _ (mem_app_right y l r h)

theorem mem_flatMap {α β : Type} (f : α → List β) (y : β) : ∀ (l : List α) (p : α), p ∈ l → y ∈ f p → y ∈ l.flatMap f
  | [], _, h, _ => nomatch h
  | q :: l, p, h, hy => by
    show y ∈ f q ++ l.flatMap f
    cases h with
    | head => exact mem_app_left y _ _ hy
    | tail _ h' => exact mem_app_right y _ _ (mem_flatMap f y l p h' hy)

theorem mem_left (x : Nat) (l A B : List Nat) (h : (A, B) ∈ splits l) : (x :: A, B) ∈ splits (x :: l) :=
  mem_flatMap _ _ (splits l) (A, B) h (List.Mem.head _)

theorem mem_right (x : Nat) (l A B : List Nat) (h : (A, B) ∈ splits l) : (A, x :: B) ∈ splits (x :: l) :=
  mem_flatMap _ _ (splits l) (A, B) h (List.Mem.tail _ (List.Mem.head _))

theorem mem_nil : (([] : List Nat), ([] : List Nat)) ∈ splits [] := List.Mem.head _

theorem all_elim {α : Type} (f : α → Bool) : ∀ (l : List α) (x : α), l.all f = true → x ∈ l → f x = true
  | [], _, _, h => nomatch h
  | y :: l, x, ha, h => by
    have ha' : (f y && l.all f) = true := ha
    cases hy : f y with
    | false => rw [hy] at ha'; exact nomatch ha'
    | true =>
      rw [hy] at ha'
      cases h with
      | head => exact hy
      | tail _ h' => exact all_elim f l x ha' h'

theorem split_false (m : Nat) (c A B : List Nat) (hmem : (A, B) ∈ splits c) (ha0 : A ≠ []) (hb0 : B ≠ [])
    (ha : bal m A = true) (hb : bal m B = true) : indec m c = false := by
  cases hi : indec m c with
  | false => rfl
  | true =>
    have e := all_elim _ (splits c) (A, B) hi hmem
    cases A with
    | nil => exact absurd rfl ha0
    | cons x A' => cases B with
      | nil => exact absurd rfl hb0
      | cons y B' =>
        have e' : (false || false || !(bal m (x :: A') && bal m (y :: B'))) = true := e
        rw [ha, hb] at e'; exact nomatch e'


theorem pair_bal' (M x y : Nat) (hxy : x + y = M) (hx0 : 0 < x) (hy0 : 0 < y) : bal M [x, y] = true := by
  cases M with
  | zero => rw [← Nat.add_zero 0] at hxy; exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ (by
      have t := Nat.le_add_right x y; rw [hxy] at t; exact Nat.lt_succ_of_le t)) (Nat.zero_le x)) (Nat.ne_of_gt hx0)
  | succ m' => exact pair_bal m' x y hxy hx0 hy0

theorem pos_mul (c b : Nat) (hc : 0 < c) (hb : 0 < b) : 0 < c * b := Nat.mul_pos hc hb

/-- QFam q = 4, k = 2b: the character splits as {7b, b} ⊔ {5b, 3b, 4b}. -/
theorem q4_half (b : Nat) (hb : 0 < b) :
    indec (4 * (2 * b)) (gl (fun i => b + i * (2 * b)) 4 ++ [4 * (2 * b) - 4 * b]) = false := by
  have e : gl (fun i => b + i * (2 * b)) 4 ++ [4 * (2 * b) - 4 * b] = [7 * b, 5 * b, 3 * b, b, 4 * b] := by
    show [b + 3 * (2 * b), b + 2 * (2 * b), b + 1 * (2 * b), b + 0 * (2 * b), 4 * (2 * b) - 4 * b] = _
    have e4 : 4 * (2 * b) - 4 * b = 4 * b := by
      rw [show 4 * (2 * b) = 4 * b + 4 * b by lib_nat]; exact ModHand.add_sub' _ _
    rw [e4, show b + 3 * (2 * b) = 7 * b by lib_nat, show b + 2 * (2 * b) = 5 * b by lib_nat,
      show b + 1 * (2 * b) = 3 * b by lib_nat, show b + 0 * (2 * b) = b by lib_nat]
  rw [e]
  have hm : 4 * (2 * b) = 4 * b + 4 * b := by lib_nat
  apply split_false _ _ [7 * b, b] [5 * b, 3 * b, 4 * b]
    (mem_left _ _ _ _ (mem_right _ _ _ _ (mem_right _ _ _ _ (mem_left _ _ _ _ (mem_right _ _ _ _ mem_nil)))))
    (fun h => nomatch h) (fun h => nomatch h)
  · exact pair_bal' _ _ _ (by lib_nat) (pos_mul 7 b (Nat.succ_pos 6) hb) hb
  · have p1 := pair_bal' (4 * (2 * b)) (5 * b) (3 * b) (by lib_nat) (pos_mul 5 b (Nat.succ_pos 4) hb) (pos_mul 3 b (Nat.succ_pos 2) hb)
    have p2 : bal (4 * (2 * b)) [4 * b] = true := by rw [hm]; exact half_bal_even _ (pos_mul 4 b (Nat.succ_pos 3) hb)
    exact bal_append _ [5 * b, 3 * b] [4 * b] p1 p2

theorem rev3 (x y z : Nat) : List.Perm [z, y, x] [x, y, z] :=
  List.Perm.trans (List.Perm.swap y z [x]) (List.Perm.trans (List.Perm.cons y (List.Perm.swap x z [])) (List.Perm.swap x y [z]))

/-- The Triple(x) character at m = 12b with h = 6b. -/
theorem tri12 (b x : Nat) (hb : 0 < b) (hx0 : 0 < x) (hx : x < 6 * b) :
    bal (12 * b) [x, 6 * b + x, 12 * b - (x + x)] = true := by
  cases b with
  | zero => exact absurd hb (Nat.lt_irrefl 0)
  | succ b' =>
    have t := Triple.triple_bal (6 * b' + 5) x hx0 (by
      rw [show 6 * b' + 5 + 1 = 6 * (b' + 1) by lib_nat]; exact hx)
    rw [show 6 * b' + 5 + 1 = 6 * (b' + 1) by lib_nat, show 6 * (b' + 1) + 6 * (b' + 1) = 12 * (b' + 1) by lib_nat] at t
    exact t

/-- QFam q = 4, k = 3b, a = b: {10b, 7b, b} ⊔ {4b, 8b}. -/
theorem q4_third (b : Nat) (hb : 0 < b) :
    indec (4 * (3 * b)) (gl (fun i => b + i * (3 * b)) 4 ++ [4 * (3 * b) - 4 * b]) = false := by
  have e : gl (fun i => b + i * (3 * b)) 4 ++ [4 * (3 * b) - 4 * b] = [10 * b, 7 * b, 4 * b, b, 8 * b] := by
    show [b + 3 * (3 * b), b + 2 * (3 * b), b + 1 * (3 * b), b + 0 * (3 * b), 4 * (3 * b) - 4 * b] = _
    have e4 : 4 * (3 * b) - 4 * b = 8 * b := by
      rw [show 4 * (3 * b) = 8 * b + 4 * b by lib_nat]; exact ModHand.add_sub' _ _
    rw [e4, show b + 3 * (3 * b) = 10 * b by lib_nat, show b + 2 * (3 * b) = 7 * b by lib_nat,
      show b + 1 * (3 * b) = 4 * b by lib_nat, show b + 0 * (3 * b) = b by lib_nat]
  rw [e, show 4 * (3 * b) = 12 * b by lib_nat]
  apply split_false _ _ [10 * b, 7 * b, b] [4 * b, 8 * b]
    (mem_left _ _ _ _ (mem_left _ _ _ _ (mem_right _ _ _ _ (mem_left _ _ _ _ (mem_right _ _ _ _ mem_nil)))))
    (fun h => nomatch h) (fun h => nomatch h)
  · have t := tri12 b b hb hb (by
      rw [show 6 * b = b + 5 * b by lib_nat]; exact Nat.lt_add_of_pos_right (pos_mul 5 b (Nat.succ_pos 4) hb))
    rw [show 6 * b + b = 7 * b by lib_nat, show 12 * b - (b + b) = 10 * b by
      rw [show 12 * b = 10 * b + (b + b) by lib_nat]; exact ModHand.add_sub' _ _] at t
    rw [← t]; exact IndecPerm.bal_perm _ (rev3 _ _ _)
  · exact pair_bal' _ _ _ (by lib_nat) (pos_mul 4 b (Nat.succ_pos 3) hb) (pos_mul 8 b (Nat.succ_pos 7) hb)

/-- QFam q = 4, k = 3b, a = 2b (2k = 3a): {11b, 5b, 2b} ⊔ {8b, 4b}. -/
theorem q4_twothird (b : Nat) (hb : 0 < b) :
    indec (4 * (3 * b)) (gl (fun i => 2 * b + i * (3 * b)) 4 ++ [4 * (3 * b) - 4 * (2 * b)]) = false := by
  have e : gl (fun i => 2 * b + i * (3 * b)) 4 ++ [4 * (3 * b) - 4 * (2 * b)] = [11 * b, 8 * b, 5 * b, 2 * b, 4 * b] := by
    show [2 * b + 3 * (3 * b), 2 * b + 2 * (3 * b), 2 * b + 1 * (3 * b), 2 * b + 0 * (3 * b), 4 * (3 * b) - 4 * (2 * b)] = _
    have e4 : 4 * (3 * b) - 4 * (2 * b) = 4 * b := by
      rw [show 4 * (3 * b) = 4 * b + 4 * (2 * b) by lib_nat]; exact ModHand.add_sub' _ _
    rw [e4, show 2 * b + 3 * (3 * b) = 11 * b by lib_nat, show 2 * b + 2 * (3 * b) = 8 * b by lib_nat,
      show 2 * b + 1 * (3 * b) = 5 * b by lib_nat, show 2 * b + 0 * (3 * b) = 2 * b by lib_nat]
  rw [e, show 4 * (3 * b) = 12 * b by lib_nat]
  apply split_false _ _ [11 * b, 5 * b, 2 * b] [8 * b, 4 * b]
    (mem_left _ _ _ _ (mem_right _ _ _ _ (mem_left _ _ _ _ (mem_left _ _ _ _ (mem_right _ _ _ _ mem_nil)))))
    (fun h => nomatch h) (fun h => nomatch h)
  · have t := tri12 b (5 * b) hb (pos_mul 5 b (Nat.succ_pos 4) hb) (by
      rw [show 6 * b = 5 * b + b by lib_nat]; exact Nat.lt_add_of_pos_right hb)
    rw [show 6 * b + 5 * b = 11 * b by lib_nat, show 12 * b - (5 * b + 5 * b) = 2 * b by
      rw [show 12 * b = 2 * b + (5 * b + 5 * b) by lib_nat]; exact ModHand.add_sub' _ _] at t
    rw [← t]; exact IndecPerm.bal_perm _ (List.Perm.swap (5 * b) (11 * b) [2 * b])
  · exact pair_bal' _ _ _ (by lib_nat) (pos_mul 8 b (Nat.succ_pos 7) hb) (pos_mul 4 b (Nat.succ_pos 3) hb)

end SplitFalse

#print axioms SplitFalse.mem_flatMap
#print axioms SplitFalse.all_elim
#print axioms SplitFalse.split_false
#print axioms SplitFalse.q4_half
#print axioms SplitFalse.q4_third
#print axioms SplitFalse.q4_twothird
