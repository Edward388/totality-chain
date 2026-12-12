/-
  T330 piece 974. found/Pnp974 -- truth tables through the circuit value language (route (a)-3,
  toward Q3B in P_RM: the table tabD of a circuit description, used in the inner condition of
  Kannan's language, is the list of the values of cvpZ (Pnp968) on the pairs enc y d for the
  inputs y of length m, so computing tables reduces to the polynomial-time circuit value test).

  asg_rdW: asg and rdW read the same bits. map_congr': lists mapped by pointwise equal maps are
  equal. tab_cvp: tabC m C o is the map of y |-> cvpZ (enc y (encD C o)) over allBits m.
  tabD_cvp: the same for tabD on a description encD C o.
    * asg_rdW, map_congr', tab_cvp, tabD_cvp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp968
import found.Pnp754

namespace Found.Pnp974

open Found.Pnp4 (enc)
open Found.Pnp8 (allBits)
open Found.Pnp191 (asg)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp760 (encD tabC tabD tabD_encD)
open Found.Pnp968 (cvpZ cvp_enc)

theorem asg_rdW : forall (y : List Bool) (i : Nat), asg y i = rdW y i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: y, i + 1 => asg_rdW y i

theorem map_congr' {α β : Type} (f g : α -> β) (h : forall a, f a = g a) : forall l : List α, l.map f = l.map g
  | [] => rfl
  | a :: l => by
    show f a :: l.map f = g a :: l.map g
    rw [h a, map_congr' f g h l]

theorem tab_cvp (m : Nat) (C : Circ) (o : Nat) :
    tabC m C o = (allBits m).map (fun y => cvpZ (enc y (encD C o))) := by
  show (allBits m).map (fun y => rdW (evalC (asg y) C) o) = _
  refine map_congr' _ _ (fun y => ?_) (allBits m)
  show rdW (Found.Pnp679.accC (asg y) [] C) o = cvpZ (enc y (encD C o))
  rw [cvp_enc, Found.Pnp754.accC_congr (asg y) (rdW y) (asg_rdW y) [] C]
  rfl

theorem tabD_cvp (m : Nat -> Nat) (x : List Bool) (C : Circ) (o : Nat) :
    tabD m x (encD C o) = (allBits (m x.length)).map (fun y => cvpZ (enc y (encD C o))) := by
  rw [tabD_encD, tab_cvp]

end Found.Pnp974

#print axioms Found.Pnp974.asg_rdW
#print axioms Found.Pnp974.map_congr'
#print axioms Found.Pnp974.tab_cvp
#print axioms Found.Pnp974.tabD_cvp
