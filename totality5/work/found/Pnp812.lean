/-
  T330 piece 812. found/Pnp812 -- every table is the table of a one-wire circuit (route (a)-3:
  the Shannon upper bound in the circuit model of Pnp679, the trivial side of the easy-witness
  cell).

  iv s m lists the input variables s, ..., s + m - 1. On an input x of length m the variables
  iv 0 m read x back (mapV_iv). So the one-wire circuit [tabV (iv 0 m) g] computes g on inputs of
  length m with at most 3 pow2 m size (shannon_up), and its table is the table of g (shannon_tab).
  Hence every witness of length pow2 m is described by a circuit of size O(pow2 m): the
  easy-witness cell A3-EW is a statement only about circuits much smaller than the witness, and the
  check A3-SAT must use that smallness.
    * iv; len_iv, asg_app, mapV_iv, shannon_up, shannon_tab.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp769
import found.Owf140

namespace Found.Pnp812

open Found.Pnp9 (pow2)
open Found.Pnp314 (FmV evV gatesV mapV tabV ev_tabV gates_tabV)
open Found.Pnp679 (Circ rdV rdW evalC sizeC)
open Found.Pnp191 (asg)
open Found.Pnp760 (tabC)
open Found.Pnp769 (tabL tab_of_circ)
open Found.Pnp763 (len_app')

def iv : Nat -> Nat -> List (Sum Nat Nat)
  | _, 0 => []
  | s, m + 1 => .inl s :: iv (s + 1) m

theorem len_iv : forall (s m : Nat), (iv s m).length = m
  | _, 0 => rfl
  | s, m + 1 => congrArg Nat.succ (len_iv (s + 1) m)

theorem asg_app : forall (y : List Bool) (b : Bool) (x : List Bool), asg (y ++ b :: x) y.length = b
  | [], _, _ => rfl
  | _ :: y, b, x => asg_app y b x

theorem mapV_iv (vs : List Bool) : forall (x y : List Bool),
    mapV (rdV (asg (y ++ x)) vs) (iv y.length x.length) = x
  | [], _ => rfl
  | b :: x, y => by
    show asg (y ++ b :: x) y.length :: mapV (rdV (asg (y ++ b :: x)) vs) (iv (y.length + 1) x.length) = b :: x
    rw [asg_app]
    have e : y ++ b :: x = (y ++ [b]) ++ x := (Found.Owf140.app_assoc' y [b] x).symm
    have l : (y ++ [b]).length = y.length + 1 := len_app' y [b]
    rw [e, ← l, mapV_iv vs x (y ++ [b])]

theorem shannon_up (m : Nat) (g : List Bool -> Bool) :
    Exists fun C : Circ => Exists fun o : Nat => sizeC C + 2 <= 3 * pow2 m /\
      forall x : List Bool, x.length = m -> rdW (evalC (asg x) C) o = g x := by
  refine ⟨[tabV (iv 0 m) g], 0, ?_, fun x hx => ?_⟩
  · have h := gates_tabV (iv 0 m) g
    rw [len_iv] at h
    exact h
  · show evV (rdV (asg x) []) (tabV (iv 0 m) g) = g x
    rw [ev_tabV, ← hx]
    exact congrArg g (mapV_iv [] x [])

theorem shannon_tab (m : Nat) (g : List Bool -> Bool) :
    Exists fun C : Circ => Exists fun o : Nat => sizeC C + 2 <= 3 * pow2 m /\ tabC m C o = tabL m g :=
  match shannon_up m g with
  | ⟨C, o, hs, hc⟩ => ⟨C, o, hs, tab_of_circ m g C o hc⟩

end Found.Pnp812

#print axioms Found.Pnp812.len_iv
#print axioms Found.Pnp812.asg_app
#print axioms Found.Pnp812.mapV_iv
#print axioms Found.Pnp812.shannon_up
#print axioms Found.Pnp812.shannon_tab
