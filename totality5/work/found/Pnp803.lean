/-
  T330 piece 803. found/Pnp803 -- the length of the token stream (route (a)-3, CVP: the pass of
  Pnp800 has one token per formula node and one mark per wire).

  The postfix tokens of a formula number its nodes (len_pf, Pnp772.nodesF); the circuit stream
  has the node count of every wire plus one mark per wire (len_pfC). So the pass of Pnp800 makes
  mxN C + |C| moves, each a constant stack operation or a read of one input bit or earlier wire.
    * len_map'', len_pf, len_pfC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp800
import found.Pnp772
import found.Pnp763

namespace Found.Pnp803

open Found.Pnp314 (FmV)
open Found.Pnp679 (Circ)
open Found.Pnp763 (len_app')
open Found.Pnp772 (nodesF mxN)
open Found.Pnp797 (Tok pf)
open Found.Pnp800 (CT pfC)

theorem len_map'' {α β : Type} (f : α -> β) : forall l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map'' f l)

theorem len_pf : forall f : FmV (Sum Nat Nat), (pf f).length = nodesF f
  | .var _ => rfl
  | .cst _ => rfl
  | .neg f => by
    show (pf f ++ [Tok.neg]).length = nodesF f + 1
    rw [len_app', len_pf f]
    rfl
  | .and f g => by
    show (pf f ++ pf g ++ [Tok.and]).length = nodesF f + nodesF g + 1
    rw [len_app', len_app', len_pf f, len_pf g]
    rfl
  | .or f g => by
    show (pf f ++ pf g ++ [Tok.or]).length = nodesF f + nodesF g + 1
    rw [len_app', len_app', len_pf f, len_pf g]
    rfl

theorem len_pfC : forall C : Circ, (pfC C).length = mxN C + C.length
  | [] => rfl
  | g :: C => by
    show ((pf g).map CT.tok ++ CT.endW :: pfC C).length = nodesF g + mxN C + (C.length + 1)
    rw [len_app', len_map'', len_pf]
    show nodesF g + ((pfC C).length + 1) = _
    rw [len_pfC C, Nat.add_assoc (mxN C) C.length 1]
    exact (Nat.add_assoc _ _ _).symm

end Found.Pnp803

#print axioms Found.Pnp803.len_map''
#print axioms Found.Pnp803.len_pf
#print axioms Found.Pnp803.len_pfC
