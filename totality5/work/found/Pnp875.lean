/-
  T330 piece 875. found/Pnp875 -- witnesses computed in P_RM are easy (route (a)-3: the easy
  witness side of the Williams frame; if a P_RM procedure gives bit number valL y of a witness for
  x from (y, x), then every such witness is the truth table of a circuit of polynomial size over
  the index y).

  valL y is the number written by y, low bit first. EasyTab wit mOf e says: for every x there is a
  circuit Tx of size at most pe e (mOf |x| + |x|) and a wire o with wire o of Tx on y equal to
  wit x (valL y) for every y of length mOf |x|. If L2 is in P_RM and L2 (y ++ x) = wit x (valL y)
  for every y of length mOf |x|, then EasyTab holds for some e (easy_of_prm).
    * valL, EasyTab; easy_of_prm.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp866

namespace Found.Pnp875

open Found.Pnp3 (PE pe)
open Found.Owf2 (bv)
open Found.Pnp679 (Circ rdW evalC sizeC)
open Found.Pnp191 (asg)
open Found.Owf4 (InPrm)
open Found.Pnp866 (slice_circ)

def valL : List Bool -> Nat
  | [] => 0
  | b :: y => bv b + 2 * valL y

def EasyTab (wit : List Bool -> Nat -> Bool) (mOf : Nat -> Nat) (e : PE) : Prop :=
  forall x : List Bool, Exists fun Tx : Circ => Exists fun o : Nat =>
    sizeC Tx <= pe e (mOf x.length + x.length) /\
    forall y : List Bool, y.length = mOf x.length -> rdW (evalC (asg y) Tx) o = wit x (valL y)

theorem easy_of_prm (wit : List Bool -> Nat -> Bool) (mOf : Nat -> Nat) (L2 : List Bool -> Bool) (h : InPrm L2)
    (hw : forall x y : List Bool, y.length = mOf x.length -> L2 (y ++ x) = wit x (valL y)) :
    Exists fun e : PE => EasyTab wit mOf e := by
  obtain ⟨e, hC⟩ := slice_circ L2 h
  refine ⟨e, fun x => ?_⟩
  obtain ⟨Tx, o, hs, hv⟩ := hC (mOf x.length) x
  exact ⟨Tx, o, hs, fun y hy => by rw [hv y hy]; exact hw x y hy⟩

end Found.Pnp875

#print axioms Found.Pnp875.easy_of_prm
