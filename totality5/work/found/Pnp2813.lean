/-
  T330 piece 2813. found/Pnp2813 -- W53s attack (d), step d-6: identifying inputs keeps the circuit shape.
  If p maps the n inputs onto the m inputs (every j < m is hit), a depth-2 MOD_6 circuit (Top6, Pnp2612) for AND_n
  gives one for AND_m with the same number of gates (top6_pull): each gate's coefficients are collected along p (pull,
  Pnp2786), and AND_n of y o p is AND_m of y. With top6_restrict (Pnp2811) this makes the gate count needed for AND
  monotone in n and closed under any surjective identification of inputs; a lower bound for one n carries to all
  larger n (top6_down).
    * top6_pull, top6_down.
  CIC dependence: none.
-/
import found.Pnp2812
namespace Found.Pnp2813
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2786 (pull)

/-- **Identifying inputs along a surjection keeps a depth-2 MOD_6 circuit for AND.** -/
theorem top6_pull (p : Nat -> Nat) (n m c : Nat) (hp : forall i, i < n -> p i < m)
    (hs : forall j, j < m -> Exists fun i => i < n /\ p i = j) (gs : List Gate) (h : Found.Pnp2612.Top6 n c gs) :
    Found.Pnp2612.Top6 m c (gs.map (pull p n)) /\ (gs.map (pull p n)).length = gs.length := by
  refine ⟨⟨fun g' hg' v => ?_, fun y => ?_⟩, Found.Pnp2811.len_map gs⟩
  · obtain ⟨g, hg, e⟩ := Found.Pnp2643.mem_map_inv (pull p n) g' gs hg'
    rw [<- e]
    exact h.1 g hg v
  · rw [Found.Pnp2786.cnt_pull p n m hp y gs, h.2 (fun i => y (p i))]
    cases e : LibAccDagAnd.andB y m with
    | true => exact Found.Pnp2786.andB_pull p n m hp y e
    | false => exact Found.Pnp2786.andB_pull0 p n m hs y e

/-- **A gate bound for AND on m inputs that fails also fails on every larger input count.** -/
theorem top6_down (m d c : Nat) (gs : List Gate) (h : Found.Pnp2612.Top6 (m + d) c gs) :
    Exists fun gs' : List Gate => Found.Pnp2612.Top6 m c gs' /\ gs'.length = gs.length :=
  ⟨_, Found.Pnp2811.top6_restrict m d c gs h⟩

end Found.Pnp2813

#print axioms Found.Pnp2813.top6_pull
#print axioms Found.Pnp2813.top6_down
