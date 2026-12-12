/-
  T330 piece 866. found/Pnp866 -- circuits for the slices of a P_RM language (route (a)-3: if the
  bits of witnesses are computed in P_RM from (index, instance), then for every instance the
  witness table has a small circuit over the index; this is the easy side of an easy-witness
  statement, and it goes through P_RM inside P/poly, Pnp757).

  optB x l is some (bit l of x) below |x| and none past it; fixAt m x leaves the first m inputs free
  and fixes the next |x| inputs to x. Merging fixAt |y| x with the assignment of y gives the
  assignment of y ++ x everywhere (mrg_fix). So for L2 in P_RM and every instance x and index length
  m there is a circuit Tx with size at most pe e (m + |x|) whose wire o is L2 (y ++ x) on every index
  y of length m (slice_circ).
    * optB, fixAt; mrg_opt, mrg_fix, slice_circ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp863
import found.Pnp757

namespace Found.Pnp866

open Found.Pnp3 (PE pe)
open Found.Pnp679 (Circ rdW evalC sizeC InPpoly)
open Found.Pnp191 (asg)
open Found.Owf4 (InPrm)
open Found.Pnp757 (p_rm_ppoly)
open Found.Pnp863 (hwC mrg mrgI evalC_hw sizeC_hw)
open Found.Pnp763 (len_app')

def optB : List Bool -> Nat -> Option Bool
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: x, l + 1 => optB x l

def fixAt : Nat -> List Bool -> Nat -> Option Bool
  | 0, x, j => optB x j
  | _ + 1, _, 0 => none
  | m + 1, x, j + 1 => fixAt m x j

theorem mrg_opt : forall (x : List Bool) (l : Nat), mrgI (optB x l) false = asg x l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: x, l + 1 => mrg_opt x l

theorem mrg_fix (x : List Bool) : forall (y : List Bool) (j : Nat), mrg (fixAt y.length x) (asg y) j = asg (y ++ x) j
  | [], j => mrg_opt x j
  | _ :: _, 0 => rfl
  | _ :: y, j + 1 => mrg_fix x y j

theorem slice_circ (L2 : List Bool -> Bool) (h : InPrm L2) :
    Exists fun e : PE => forall (m : Nat) (x : List Bool), Exists fun Tx : Circ => Exists fun o : Nat =>
      sizeC Tx <= pe e (m + x.length) /\
      forall y : List Bool, y.length = m -> rdW (evalC (asg y) Tx) o = L2 (y ++ x) := by
  obtain ⟨e, hC⟩ := p_rm_ppoly L2 h
  refine ⟨e, fun m x => ?_⟩
  obtain ⟨C, o, hs, hv⟩ := hC (m + x.length)
  refine ⟨hwC (fixAt m x) C, o, by rw [sizeC_hw]; exact hs, fun y hy => ?_⟩
  rw [evalC_hw, ← hy]
  have e1 : evalC (mrg (fixAt y.length x) (asg y)) C = evalC (asg (y ++ x)) C :=
    Found.Pnp836.accC_congr _ _ (mrg_fix x y) [] C
  rw [e1]
  exact hv (y ++ x) (by rw [len_app', hy])

end Found.Pnp866

#print axioms Found.Pnp866.mrg_opt
#print axioms Found.Pnp866.mrg_fix
#print axioms Found.Pnp866.slice_circ
