/-
  T330 piece 688. found/Pnp688 -- one layer of the circuit of a layered machine (route (a)-3, step
  (a3-1): the circuit for a time-T machine, toward P_RM inside P/poly).

  The previous layer sits on the wires o + j * k + b (cell j, bit b). The layer layerC is the list,
  cell by cell and bit by bit, of the layer formulas LF j b (Pnp314) renamed to those wires (Pnp685).
  It has (W + 1) * k wires (len_layer), and its wire j * k + b is the renamed LF j b (nth_layer).
    * fw, rowC, layerC; e1, nthG_app_l, nthG_app_r, len_row, nth_row, len_layer, mul_lt, nth_layer.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp685
import lib.Semi

namespace Found.Pnp688

open Found.Pnp314 (FmV LF)
open Found.Pnp650 (len_app)
open Found.Pnp679 (Circ)
open Found.Pnp682 (nthG)
open Found.Pnp685 (renF)

/-- The wire formula of cell j, bit b, reading the previous layer at offset o. -/
def fw (delta : List Bool -> Nat -> Bool) (k W o j b : Nat) : FmV (Sum Nat Nat) :=
  renF (fun p : Nat × Nat => Sum.inr (o + p.1 * k + p.2)) (LF delta k W j b)

/-- The bits 0, ..., n - 1 of cell j. -/
def rowC (delta : List Bool -> Nat -> Bool) (k W o j : Nat) : Nat -> Circ
  | 0 => []
  | n + 1 => rowC delta k W o j n ++ [fw delta k W o j n]

/-- The cells 0, ..., J - 1, each with its k bits. -/
def layerC (delta : List Bool -> Nat -> Bool) (k W o : Nat) : Nat -> Circ
  | 0 => []
  | J + 1 => layerC delta k W o J ++ rowC delta k W o J k

theorem e1 (a i : Nat) : a + 1 + i = a + i + 1 := by lib_nat

theorem nthG_app_l : forall (A B : Circ) (i : Nat), i < A.length -> nthG (A ++ B) i = nthG A i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => nthG_app_l A B i (Nat.lt_of_succ_lt_succ h)

theorem nthG_app_r : forall (A B : Circ) (i : Nat), nthG (A ++ B) (A.length + i) = nthG B i
  | [], B, i => by
    show nthG B (0 + i) = nthG B i
    rw [Nat.zero_add]
  | g :: A, B, i => by
    show nthG (g :: (A ++ B)) (A.length + 1 + i) = nthG B i
    rw [e1]
    exact nthG_app_r A B i

theorem len_row (delta : List Bool -> Nat -> Bool) (k W o j : Nat) : forall n, (rowC delta k W o j n).length = n
  | 0 => rfl
  | n + 1 => by
    show (rowC delta k W o j n ++ [fw delta k W o j n]).length = n + 1
    rw [len_app, len_row delta k W o j n]
    rfl

theorem nth_row (delta : List Bool -> Nat -> Bool) (k W o j : Nat) : forall n b, b < n ->
    nthG (rowC delta k W o j n) b = fw delta k W o j b
  | 0, b, h => absurd h (Nat.not_lt_zero b)
  | n + 1, b, h => by
    show nthG (rowC delta k W o j n ++ [fw delta k W o j n]) b = fw delta k W o j b
    cases Nat.lt_or_ge b n with
    | inl hb =>
      rw [nthG_app_l _ _ b (by rw [len_row]; exact hb)]
      exact nth_row delta k W o j n b hb
    | inr hb =>
      have e : b = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hb
      rw [e]
      have q := nthG_app_r (rowC delta k W o j n) [fw delta k W o j n] 0
      rw [len_row, Nat.add_zero] at q
      exact q

theorem len_layer (delta : List Bool -> Nat -> Bool) (k W o : Nat) : forall J, (layerC delta k W o J).length = J * k
  | 0 => (Nat.zero_mul k).symm
  | J + 1 => by
    show (layerC delta k W o J ++ rowC delta k W o J k).length = (J + 1) * k
    rw [len_app, len_layer delta k W o J, len_row, Nat.succ_mul]

theorem mul_lt (j J k b : Nat) (hj : j < J) (hb : b < k) : j * k + b < J * k := by
  have q : j * k + b < j * k + k := Nat.add_lt_add_left hb _
  exact Nat.lt_of_lt_of_le q (by rw [<- Nat.succ_mul]; exact Nat.mul_le_mul_right k hj)

/-- Wire j * k + b of the layer is the renamed formula of cell j, bit b. -/
theorem nth_layer (delta : List Bool -> Nat -> Bool) (k W o : Nat) : forall J j b, j < J -> b < k ->
    nthG (layerC delta k W o J) (j * k + b) = fw delta k W o j b
  | 0, j, _, h, _ => absurd h (Nat.not_lt_zero j)
  | J + 1, j, b, hj, hb => by
    show nthG (layerC delta k W o J ++ rowC delta k W o J k) (j * k + b) = fw delta k W o j b
    cases Nat.lt_or_ge j J with
    | inl hjJ =>
      rw [nthG_app_l _ _ _ (by rw [len_layer]; exact mul_lt j J k b hjJ hb)]
      exact nth_layer delta k W o J j b hjJ hb
    | inr hjJ =>
      have e : j = J := Nat.le_antisymm (Nat.le_of_lt_succ hj) hjJ
      rw [e]
      have q := nthG_app_r (layerC delta k W o J) (rowC delta k W o J k) b
      rw [len_layer] at q
      rw [q]
      exact nth_row delta k W o J k b hb

end Found.Pnp688

#print axioms Found.Pnp688.e1
#print axioms Found.Pnp688.nthG_app_l
#print axioms Found.Pnp688.nthG_app_r
#print axioms Found.Pnp688.len_row
#print axioms Found.Pnp688.nth_row
#print axioms Found.Pnp688.len_layer
#print axioms Found.Pnp688.mul_lt
#print axioms Found.Pnp688.nth_layer
