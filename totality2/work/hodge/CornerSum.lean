/-
  hodge/CornerSum.lean — HODGE goal HC-T3d-3a (sums over the lattice corners, coordinate by coordinate): for a
  complex-rational function t on index lists, the gadd-sum over corners (d + 1) n (stmt/hodgef/Simplex) is the
  sum over the first coordinate i <= n of the sums over the corners c of corners d n with i + sum c + d + 1 <= n
  of t (i :: c). This is the structural step for regrouping the Riemann sums of the lattice k m by the cells of
  the lattice k (HC-T3d), and for the sum over filter and map.
    gadd_assoc, gadd_zero, zero_gadd     the additive laws of complex rationals used here
    gsumL                                the gadd-sum of a list
    fold_shiftG                          a fold of gadd from a is a plus the fold from 0
    foldl_app, gsum_app                  sums over an append
    gsum_map                             sums over a map
    gsumS, gsum_fold_app                 sums over a fold of appends
    corners_sum                          the statement
  Lean 4 core plus stmt/hodgef/Simplex, lib/RingTac. Proofs by hand.
-/
import stmt.hodgef.Simplex
import lib.RingTac

namespace CornerSum
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add

theorem gadd_assoc (a b c : GQ) : gadd (gadd a b) c = gadd a (gadd b c) := by
  have e1 : A (A a.1 b.1) c.1 = A a.1 (A b.1 c.1) := by lib_ring
  have e2 : A (A a.2 b.2) c.2 = A a.2 (A b.2 c.2) := by lib_ring
  show (A (A a.1 b.1) c.1, A (A a.2 b.2) c.2) = (A a.1 (A b.1 c.1), A a.2 (A b.2 c.2))
  rw [e1, e2]

theorem gadd_zero (a : GQ) : gadd a gzero = a := by
  have e1 : A a.1 ratR.zero = a.1 := by lib_ring
  have e2 : A a.2 ratR.zero = a.2 := by lib_ring
  show (A a.1 ratR.zero, A a.2 ratR.zero) = a
  rw [e1, e2]

theorem zero_gadd (a : GQ) : gadd gzero a = a := by
  have e1 : A ratR.zero a.1 = a.1 := by lib_ring
  have e2 : A ratR.zero a.2 = a.2 := by lib_ring
  show (A ratR.zero a.1, A ratR.zero a.2) = a
  rw [e1, e2]

/-- The gadd-sum of a list. -/
def gsumL {α : Type} (t : α → GQ) (l : List α) : GQ := l.foldl (fun s c => gadd s (t c)) gzero

theorem fold_shiftG {α : Type} (t : α → GQ) : ∀ (l : List α) (a : GQ),
    l.foldl (fun s c => gadd s (t c)) a = gadd a (gsumL t l)
  | [], a => (gadd_zero a).symm
  | c :: l, a => by
    show l.foldl (fun s c => gadd s (t c)) (gadd a (t c))
      = gadd a (l.foldl (fun s c => gadd s (t c)) (gadd gzero (t c)))
    rw [fold_shiftG t l (gadd a (t c)), fold_shiftG t l (gadd gzero (t c)), zero_gadd, gadd_assoc]

theorem foldl_app {α β : Type} (f : β → α → β) : ∀ (l1 l2 : List α) (a : β),
    (l1 ++ l2).foldl f a = l2.foldl f (l1.foldl f a)
  | [], _, _ => rfl
  | c :: l1, l2, a => foldl_app f l1 l2 (f a c)

/-- **Sums over an append.** -/
theorem gsum_app {α : Type} (t : α → GQ) (l1 l2 : List α) :
    gsumL t (l1 ++ l2) = gadd (gsumL t l1) (gsumL t l2) := by
  show (l1 ++ l2).foldl (fun s c => gadd s (t c)) gzero = _
  rw [foldl_app, fold_shiftG]
  rfl

/-- **Sums over a map.** -/
theorem gsum_map {α β : Type} (t : β → GQ) (f : α → β) : ∀ l : List α,
    gsumL t (l.map f) = gsumL (fun c => t (f c)) l
  | [] => rfl
  | c :: l => by
    show (l.map f).foldl (fun s c => gadd s (t c)) (gadd gzero (t (f c)))
      = l.foldl (fun s c => gadd s (t (f c))) (gadd gzero (t (f c)))
    rw [fold_shiftG t (l.map f), fold_shiftG (fun c => t (f c)) l, gsum_map t f l]

/-- The sum over a fold of appends, as a fold of sums. -/
def gsumS {α : Type} (t : α → GQ) (F : Nat → List α) (l : List Nat) : GQ :=
  l.foldl (fun s i => gadd s (gsumL t (F i))) gzero

theorem gsum_fold_app {α : Type} (t : α → GQ) (F : Nat → List α) : ∀ (l : List Nat) (a : List α),
    gsumL t (l.foldl (fun acc i => acc ++ F i) a) = gadd (gsumL t a) (gsumS t F l)
  | [], a => (gadd_zero _).symm
  | i :: l, a => by
    show gsumL t (l.foldl (fun acc i => acc ++ F i) (a ++ F i))
      = gadd (gsumL t a) (l.foldl (fun s i => gadd s (gsumL t (F i))) (gadd gzero (gsumL t (F i))))
    rw [gsum_fold_app t F l (a ++ F i), gsum_app, fold_shiftG (fun i => gsumL t (F i)) l, zero_gadd, gadd_assoc]
    rfl

/-- **The sum over the corners of dimension d + 1, first coordinate first.** -/
theorem corners_sum (t : List Nat → GQ) (d n : Nat) :
    gsumL t (corners (d + 1) n)
      = gsumS t (fun i => ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map (fun c => i :: c))
          (List.range (n + 1)) := by
  show gsumL t ((List.range (n + 1)).foldl (fun acc i =>
      acc ++ ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map (fun c => i :: c)) []) = _
  rw [gsum_fold_app]
  exact zero_gadd _

end CornerSum

#print axioms CornerSum.gadd_assoc
#print axioms CornerSum.gadd_zero
#print axioms CornerSum.zero_gadd
#print axioms CornerSum.fold_shiftG
#print axioms CornerSum.foldl_app
#print axioms CornerSum.gsum_app
#print axioms CornerSum.gsum_map
#print axioms CornerSum.gsum_fold_app
#print axioms CornerSum.corners_sum
