/-
  lib/PairSum.lean — T46 shared library (G1075): generic pair sums over a list.

  Commutative ring, g : R → R → R, lists l:
    rowS g x m       Σ_{y∈m} g x y
    fullS g m l      Σ_{x∈m} Σ_{y∈l} g x y
    pairS g l        Σ_{i<j} g x_i x_j
    full_halve       g symmetric with g x x = 0 ⇒ Σ_{x,y∈l} g x y = 2 Σ_{i<j} g x_i x_j
    full_mul         Σ_{x∈m}Σ_{y∈l} u(x) v(y) = (Σ u)(Σ v)       (product kernels)
  Ordered commutative ring (YMChain.ORing):
    pairS_nonneg     g ≥ 0 on pairs of members ⇒ 0 ≤ Σ_{i<j} g x_i x_j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PascalLC

namespace LibPairSum
open DetChain LibRing YMChain LibPascalLC

variable {R : Type} (K : CRing R) (g : R → R → R)

def rowS (x : R) : List R → R
  | [] => K.zero
  | y :: m => K.add (g x y) (rowS x m)

def colS (y : R) : List R → R
  | [] => K.zero
  | x :: m => K.add (g x y) (colS y m)

def fullS : List R → List R → R
  | [], _ => K.zero
  | x :: m, l => K.add (rowS K g x l) (fullS m l)

def pairS : List R → R
  | [] => K.zero
  | x :: l => K.add (rowS K g x l) (pairS l)

theorem col_eq_row (hs : ∀ x y, g y x = g x y) (x : R) : ∀ m : List R, colS K g x m = rowS K g x m
  | [] => rfl
  | y :: m => by show K.add (g y x) (colS K g x m) = K.add (g x y) (rowS K g x m); rw [hs, col_eq_row hs x m]

theorem full_cons_right (x : R) (l : List R) : ∀ m : List R, fullS K g m (x :: l) = K.add (colS K g x m) (fullS K g m l)
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | y :: m => by
    show K.add (K.add (g y x) (rowS K g y l)) (fullS K g m (x :: l)) = K.add (K.add (g y x) (colS K g x m)) (K.add (rowS K g y l) (fullS K g m l))
    rw [full_cons_right x l m]
    generalize g y x = a; generalize rowS K g y l = b; generalize colS K g x m = c; generalize fullS K g m l = d; lib_ring

/-- **Halving**: for symmetric g vanishing on the diagonal, Σ_{x,y} g = 2 Σ_{i<j} g. -/
theorem full_halve (hs : ∀ x y, g y x = g x y) (hd : ∀ x, g x x = K.zero) : ∀ l : List R,
    fullS K g l l = K.add (pairS K g l) (pairS K g l)
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | x :: l => by
    show K.add (K.add (g x x) (rowS K g x l)) (fullS K g l (x :: l)) = K.add (K.add (rowS K g x l) (pairS K g l)) (K.add (rowS K g x l) (pairS K g l))
    rw [full_cons_right, col_eq_row K g hs, full_halve hs hd l, hd]
    generalize rowS K g x l = a; generalize pairS K g l = b; lib_ring

def sumF (u : R → R) : List R → R
  | [] => K.zero
  | x :: l => K.add (u x) (sumF u l)

theorem row_mul (u v : R → R) (x : R) : ∀ l : List R, rowS K (fun x y => K.mul (u x) (v y)) x l = K.mul (u x) (sumF K v l)
  | [] => by show K.zero = K.mul (u x) K.zero; lib_ring
  | y :: l => by
    show K.add (K.mul (u x) (v y)) (rowS K (fun x y => K.mul (u x) (v y)) x l) = K.mul (u x) (K.add (v y) (sumF K v l))
    rw [row_mul u v x l]; lib_ring

/-- **Product kernels**: Σ_{x∈m}Σ_{y∈l} u(x)v(y) = (Σu)(Σv). -/
theorem full_mul (u v : R → R) (l : List R) : ∀ m : List R,
    fullS K (fun x y => K.mul (u x) (v y)) m l = K.mul (sumF K u m) (sumF K v l)
  | [] => by show K.zero = K.mul K.zero (sumF K v l); lib_ring
  | x :: m => by
    show K.add (rowS K (fun x y => K.mul (u x) (v y)) x l) (fullS K (fun x y => K.mul (u x) (v y)) m l) = K.mul (K.add (u x) (sumF K u m)) (sumF K v l)
    rw [row_mul, full_mul u v l m]; lib_ring

variable (O : ORing K)

theorem nn_add0 {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)

theorem rowS_nonneg (x : R) : ∀ m : List R, (∀ y, y ∈ m → O.le K.zero (g x y)) → O.le K.zero (rowS K g x m)
  | [], _ => O.le_refl _
  | y :: m, h => nn_add0 K O (h y (List.Mem.head _)) (rowS_nonneg x m (fun z hz => h z (List.Mem.tail _ hz)))

/-- **Pair sums of nonnegative terms are nonnegative.** -/
theorem pairS_nonneg : ∀ l : List R, (∀ x y, x ∈ l → y ∈ l → O.le K.zero (g x y)) → O.le K.zero (pairS K g l)
  | [], _ => O.le_refl _
  | x :: l, h => nn_add0 K O (rowS_nonneg K g O x l (fun y hy => h x y (List.Mem.head _) (List.Mem.tail _ hy)))
      (pairS_nonneg l (fun a b ha hb => h a b (List.Mem.tail _ ha) (List.Mem.tail _ hb)))

end LibPairSum

#print axioms LibPairSum.full_halve
#print axioms LibPairSum.full_mul
#print axioms LibPairSum.pairS_nonneg

#print axioms LibPairSum.col_eq_row
#print axioms LibPairSum.full_cons_right
#print axioms LibPairSum.row_mul
#print axioms LibPairSum.nn_add0
#print axioms LibPairSum.rowS_nonneg
