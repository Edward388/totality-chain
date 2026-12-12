/-
  T330 piece 315. found/Pnp315 -- the size of the layered circuit of a local machine (route W,
  circuit side).

  The circuit of Pnp314 for T steps of a local machine of width W and k bits per cell has, in each
  of its T layers, one formula LF j b for every cell j <= W and bit b < k. Counting one gate for
  each formula's output wire, its total size (sizeC) is at most T (W + 1) k 3 2^(3k)
  (sizeC_le): linear in T and W for a fixed machine.
    * sumF, sizeL, sizeC;
    * sumF_le, sizeL_le, sizeC_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp314

namespace Found.Pnp315

open Found.Pnp9 (pow2)
open Found.Pnp314 (gatesV LF size_LF)

/-- The sum of f 0, ..., f (n - 1). -/
def sumF (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => sumF f n + f n

theorem sumF_le (f : Nat -> Nat) (c : Nat) (h : forall i, f i <= c) : forall n, sumF f n <= n * c
  | 0 => by
    show 0 <= 0 * c
    rw [Nat.zero_mul]
    exact Nat.le_refl 0
  | n + 1 => by
    show sumF f n + f n <= (n + 1) * c
    rw [Nat.succ_mul]
    exact Nat.add_le_add (sumF_le f c h n) (h n)

/-- The gates of one layer: the formulas of the cells j <= W and bits b < k, plus their outputs. -/
def sizeL (delta : List Bool -> Nat -> Bool) (k W : Nat) : Nat :=
  sumF (fun j => sumF (fun b => gatesV (LF delta k W j b) + 1) k) (W + 1)

/-- The gates of T identical layers. -/
def sizeC (delta : List Bool -> Nat -> Bool) (k W T : Nat) : Nat := T * sizeL delta k W

theorem sizeL_le (delta : List Bool -> Nat -> Bool) (k W : Nat) :
    sizeL delta k W <= (W + 1) * (k * (3 * pow2 (k + (k + k)))) := by
  apply sumF_le
  intro j
  apply sumF_le
  intro b
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 2) _) (size_LF delta k W j b)

theorem sizeC_le (delta : List Bool -> Nat -> Bool) (k W T : Nat) :
    sizeC delta k W T <= T * ((W + 1) * (k * (3 * pow2 (k + (k + k))))) :=
  Nat.mul_le_mul_left T (sizeL_le delta k W)

end Found.Pnp315

#print axioms Found.Pnp315.sumF_le
#print axioms Found.Pnp315.sizeL_le
#print axioms Found.Pnp315.sizeC_le
