/-
  lib/MergeSort.lean — T46 shared library, cycle 146: merge sort (structural recursion on fuel) and correctness.

    merge f l m         merge two sorted lists (fuel f ≥ |l| + |m|)
    split l             split into two alternately
    msort f l           merge sort with fuel f
    msort_cnt           preserves counts (independent of fuel)
    distinctM l         strictB (msort |l| l)   — sortedness is checked on the result by Bool, so it need not be proved
    distinctM_sound     distinctM l = true ⇒ ∀ x, cnt x l ≤ 1   (O(n log n); DistinctB is O(n²))
  cnt is the same as in LibISort.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DistinctB
import lib.ListLemmas
import lib.Semi

namespace LibMSort
open LibBoolNat LibISort

def merge : Nat → List Nat → List Nat → List Nat
  | 0, l, m => l ++ m
  | _ + 1, [], m => m
  | _ + 1, a :: l, [] => a :: l
  | f + 1, a :: l, b :: m => cond (Nat.ble a b) (a :: merge f l (b :: m)) (b :: merge f (a :: l) m)

def split : List Nat → List Nat × List Nat
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: l => (a :: (split l).1, b :: (split l).2)

def msort : Nat → List Nat → List Nat
  | 0, l => l
  | f + 1, l => match l with
    | [] => []
    | [a] => [a]
    | a :: b :: t => merge (a :: b :: t).length (msort f (split (a :: b :: t)).1) (msort f (split (a :: b :: t)).2)

theorem cnt_append (x : Nat) : ∀ l m, cnt x (l ++ m) = cnt x l + cnt x m
  | [], m => by show cnt x m = 0 + cnt x m; rw [Nat.zero_add]
  | a :: l, m => by
    show cond (Nat.beq x a) 1 0 + cnt x (l ++ m) = cond (Nat.beq x a) 1 0 + cnt x l + cnt x m
    rw [cnt_append x l m, Nat.add_assoc]

theorem merge_cnt (x : Nat) : ∀ f l m, cnt x (merge f l m) = cnt x l + cnt x m
  | 0, l, m => cnt_append x l m
  | _ + 1, [], m => by show cnt x m = 0 + cnt x m; rw [Nat.zero_add]
  | _ + 1, a :: l, [] => by show cnt x (a :: l) = cnt x (a :: l) + 0; rfl
  | f + 1, a :: l, b :: m => by
    show cnt x (cond (Nat.ble a b) (a :: merge f l (b :: m)) (b :: merge f (a :: l) m)) = cnt x (a :: l) + cnt x (b :: m)
    cases Nat.ble a b
    · show cond (Nat.beq x b) 1 0 + cnt x (merge f (a :: l) m) = cnt x (a :: l) + (cond (Nat.beq x b) 1 0 + cnt x m)
      rw [merge_cnt x f (a :: l) m, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_comm (cond (Nat.beq x b) 1 0)]
    · show cond (Nat.beq x a) 1 0 + cnt x (merge f l (b :: m)) = cond (Nat.beq x a) 1 0 + cnt x l + cnt x (b :: m)
      rw [merge_cnt x f l (b :: m), Nat.add_assoc]

theorem split_cnt (x : Nat) : ∀ l, cnt x (split l).1 + cnt x (split l).2 = cnt x l
  | [] => rfl
  | [_] => by show _ + 0 = _; rfl
  | a :: b :: l => by
    show cond (Nat.beq x a) 1 0 + cnt x (split l).1 + (cond (Nat.beq x b) 1 0 + cnt x (split l).2)
      = cond (Nat.beq x a) 1 0 + (cond (Nat.beq x b) 1 0 + cnt x l)
    rw [← split_cnt x l]
    generalize cond (Nat.beq x a) 1 0 = p; generalize cond (Nat.beq x b) 1 0 = q
    generalize cnt x (split l).1 = s; generalize cnt x (split l).2 = t
    lib_nat

theorem msort_cnt (x : Nat) : ∀ f l, cnt x (msort f l) = cnt x l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | f + 1, a :: b :: t => by
    show cnt x (merge (a :: b :: t).length (msort f (split (a :: b :: t)).1) (msort f (split (a :: b :: t)).2)) = _
    rw [merge_cnt, msort_cnt x f, msort_cnt x f, split_cnt]

def distinctM (l : List Nat) : Bool := LibDistB.strictB (msort l.length l)

theorem distinctM_sound {l : List Nat} (h : distinctM l = true) : ∀ x, cnt x l ≤ 1 := fun x => by
  rw [← msort_cnt x l.length l]; exact LibDistB.strict_cnt _ h x

example : msort 6 [5, 3, 8, 1, 3, 2] = [1, 2, 3, 3, 5, 8] := by decide
set_option maxRecDepth 20000 in
example : distinctM ((LibList.rangeL 299).map (fun i => (i * 7) % 299)) = true := by decide

end LibMSort

#print axioms LibMSort.merge_cnt
#print axioms LibMSort.msort_cnt
#print axioms LibMSort.distinctM_sound

#print axioms LibMSort.cnt_append
#print axioms LibMSort.split_cnt
