/-
  T330 piece 2827. found/Pnp2827 -- W53s attack (b1), step b1-2: separation survives any list of adjacent swaps.
  swsG ks reads a gate's coefficients through the adjacent swaps of ks in turn. If every swap k of ks has k + 2 <= n,
  then a list of gates that separates AND on n inputs still separates AND after every gate is read through ks
  (sep_swaps). Lists of adjacent swaps give every permutation of the inputs, so a separating list comes with a whole
  family of separating lists of the same length.
    * swsG, map_swsG, sep_swap_le, sep_swaps.
  CIC dependence: none.
-/
import found.Pnp2826
namespace Found.Pnp2827
set_option autoImplicit false
open Found.Pnp2579 (Gate)
open Found.Pnp2678 (Sep)

/-- Read a gate through a list of adjacent swaps. -/
def swsG : List Nat -> Gate -> Gate
  | [], g => g
  | k :: ks, g => swsG ks (Found.Pnp2825.swG k g)

theorem map_swsG (k : Nat) (ks : List Nat) : forall gs : List Gate,
    (gs.map (Found.Pnp2825.swG k)).map (swsG ks) = gs.map (swsG (k :: ks))
  | [] => rfl
  | g :: gs => by
    show swsG ks (Found.Pnp2825.swG k g) :: (gs.map (Found.Pnp2825.swG k)).map (swsG ks) = swsG (k :: ks) g :: gs.map (swsG (k :: ks))
    rw [map_swsG k ks gs]
    rfl

theorem map_nil : forall gs : List Gate, gs.map (swsG []) = gs
  | [] => rfl
  | g :: gs => by show g :: gs.map (swsG []) = g :: gs; rw [map_nil gs]

theorem sep_swap_le (n k : Nat) (hk : k + 2 <= n) (gs : List Gate) (h : Sep n gs) : Sep n (gs.map (Found.Pnp2825.swG k)) :=
  match Nat.le.dest hk with
  | ⟨r, hr⟩ => by
    subst hr
    exact Found.Pnp2825.sep_swap k r gs h

/-- **Separation survives every list of adjacent swaps inside the inputs.** -/
theorem sep_swaps (n : Nat) : forall (ks : List Nat), (forall k, List.Mem k ks -> k + 2 <= n) ->
    forall gs : List Gate, Sep n gs -> Sep n (gs.map (swsG ks))
  | [], _, gs, h => by
    rw [map_nil gs]; exact h
  | k :: ks, hk, gs, h => by
    rw [← map_swsG k ks gs]
    exact sep_swaps n ks (fun k' hk' => hk k' (.tail _ hk')) _ (sep_swap_le n k (hk k (.head _)) gs h)

end Found.Pnp2827

#print axioms Found.Pnp2827.map_swsG
#print axioms Found.Pnp2827.map_nil
#print axioms Found.Pnp2827.sep_swap_le
#print axioms Found.Pnp2827.sep_swaps
