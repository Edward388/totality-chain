/-
  T330 piece 2679. found/Pnp2679 -- H67 path (i), piece K6d-13l: the threshold counts of the counter read from
  circuits. In the rounds (Pnp2658) the counter at hash length m counts the seed words z of the fixed list T = g m
  with hitZ m (lL+1) S z = true (wcnt). A circuit choice Cf assigns to each m and each context length qd a circuit and
  an output wire; CSpec says that at the honest input length it answers the counter's question (what Pnp2677
  .circ_counter gives under the P/poly hypothesis). Then the count from the circuits, wcntC, splitting each seed word
  z of length m (lL+1) + m into the seed take and the target drop, equals the count from hitZ (wcnt_circ).
    * len_take_add, len_drop_add, Qof, CSpec, wcntC, wcnt_circ.
  CIC dependence: none.
-/
import found.Pnp2677
namespace Found.Pnp2679
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp679 (Circ evalC rdW)
open Found.Pnp2591 (wcnt)
open Found.Pnp2644 (hitZ)
open Found.Pnp2676 (hIn)

theorem len_take_add : forall (a b : Nat) (z : List Bool), z.length = a + b -> (List.take a z).length = a
  | 0, _, _, _ => rfl
  | a + 1, b, [], h => by
    exact Nat.noConfusion (h.trans (Nat.add_right_comm a 1 b))
  | a + 1, b, _ :: z, h => by
    show (List.take a z).length + 1 = a + 1
    rw [len_take_add a b z (Nat.succ.inj (h.trans (Nat.add_right_comm a 1 b)))]

theorem len_drop_add : forall (a b : Nat) (z : List Bool), z.length = a + b -> (List.drop a z).length = b
  | 0, b, _, h => h.trans (Nat.zero_add b)
  | a + 1, b, [], h => by
    exact Nat.noConfusion (h.trans (Nat.add_right_comm a 1 b))
  | a + 1, b, _ :: z, h => len_drop_add a b z (Nat.succ.inj (h.trans (Nat.add_right_comm a 1 b)))

/-- The context string of the point q. -/
def Qof (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) : List Bool :=
  enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])))

/-- The circuit choice answers the counter's question at every honest input. -/
def CSpec (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) : Prop :=
  forall (m : Nat) (q : Prod (List (List Bool)) (List Bool)) (s t : List Bool), s.length = m * (l * L + 1) ->
    (rdW (evalC (Found.Pnp191.asg (hIn l L n m (Qof f q) (false :: Found.Pnp2654.zs (l * L)) s t)) (Cf m (Qof f q).length).1)
        (Cf m (Qof f q).length).2 = true <->
      hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) (s ++ t) = true)

/-- The count from the circuits. -/
def wcntC (n L l m : Nat) (Cf : Nat -> Nat -> Prod Circ Nat) (Q : List Bool) (T : List (List Bool)) : Nat :=
  wcnt (fun z => rdW (evalC (Found.Pnp191.asg (hIn l L n m Q (false :: Found.Pnp2654.zs (l * L))
    (List.take (m * (l * L + 1)) z) (List.drop (m * (l * L + 1)) z))) (Cf m Q.length).1) (Cf m Q.length).2) T

theorem bool_eq_of_iff : forall (a b : Bool), (a = true <-> b = true) -> a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion (h.mp rfl)
  | false, true, h => Bool.noConfusion (h.mpr rfl)

/-- **The counter's counts from circuits.** -/
theorem wcnt_circ (n L l m : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (hC : CSpec n L l f Cf)
    (q : Prod (List (List Bool)) (List Bool)) :
    forall T : List (List Bool), (forall z, List.Mem z T -> z.length = m * (l * L + 1) + m) ->
      wcntC n L l m Cf (Qof f q) T = wcnt (hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q)) T
  | [], _ => rfl
  | z :: T, hT => by
    show cond _ 1 0 + wcntC n L l m Cf (Qof f q) T = cond _ 1 0 + _
    rw [wcnt_circ n L l m f Cf hC q T (fun z' h => hT z' (.tail _ h))]
    have hs := len_take_add (m * (l * L + 1)) m z (hT z (.head _))
    have e := bool_eq_of_iff _ _ (hC m q _ (List.drop (m * (l * L + 1)) z) hs)
    rw [Found.Pnp2671.take_drop'] at e
    exact congrArg (fun b : Bool => cond b 1 0 + wcnt (hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q)) T) e

end Found.Pnp2679

#print axioms Found.Pnp2679.len_take_add
#print axioms Found.Pnp2679.len_drop_add
#print axioms Found.Pnp2679.bool_eq_of_iff
#print axioms Found.Pnp2679.wcnt_circ
