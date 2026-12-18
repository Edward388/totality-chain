/-
  T330 piece 1726. found/Pnp1726 -- the honest items by position (route (a)-2, PNP_MAP note 91 progress
  375, completeness step H6w-1): the value pass of the checker (no_vwhy, Pnp1650) reads the items by
  position, item i at Q + i itemL. The item list of ex_items (Pnp1723) is built in the order of the node
  list l, so item i is the item of the i-th node: when every node v of l has a field list Fv of L fields
  of width W with Pr v Fv, there is one field list of |l| L fields of width W such that for every
  i < |l| it splits as pre ++ (Fv ++ rest) with |pre| = i L and Pr (nthN l i) Fv (ex_itemsI); a
  strictly increasing list has increasing entries at i and i + 1 (inc_nth).

  nthN, IncL, ex_itemsI, inc_nth.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1723

namespace Found.Pnp1726

set_option autoImplicit false

open Found.Pnp1653 (AllW)
open Found.Pnp1679 (MemN)

/-- Entry i of a list of numbers (0 past the end). -/
def nthN : List Nat -> Nat -> Nat
  | [], _ => 0
  | v :: _, 0 => v
  | _ :: l, i + 1 => nthN l i

/-- Strictly increasing list. -/
def IncL : List Nat -> Prop
  | [] => True
  | _ :: [] => True
  | a :: b :: l => a < b /\ IncL (b :: l)

theorem mem_nth : forall (l : List Nat) (i : Nat), i < l.length -> MemN (nthN l i) l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => Or.inl rfl
  | _ :: l, i + 1, h => Or.inr (mem_nth l i (Nat.lt_of_succ_lt_succ h))

theorem ex_itemsI (W L : Nat) (Pr : Nat -> List (List Bool) -> Prop) :
    forall l : List Nat, (forall v, MemN v l -> Exists fun Fv : List (List Bool) => Fv.length = L /\ AllW W Fv /\ Pr v Fv) ->
    Exists fun Fs : List (List Bool) => Fs.length = l.length * L /\ AllW W Fs /\
      forall i, i < l.length -> Exists fun pre : List (List Bool) => Exists fun Fv : List (List Bool) =>
        Exists fun rest : List (List Bool) =>
          Fs = pre ++ (Fv ++ rest) /\ pre.length = i * L /\ Fv.length = L /\ Pr (nthN l i) Fv
  | [], _ => ⟨[], (Nat.zero_mul L).symm, trivial, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: l, h => by
    obtain ⟨F0, l0, w0, p0⟩ := h x (Or.inl rfl)
    obtain ⟨Fs, ls, ws, ps⟩ := ex_itemsI W L Pr l (fun v hv => h v (Or.inr hv))
    refine ⟨F0 ++ Fs, ?_, Found.Pnp1674.allW_app W _ _ w0 ws, ?_⟩
    · rw [Found.Pnp1674.len_appL, l0, ls]
      show L + l.length * L = (l.length + 1) * L
      rw [Nat.succ_mul, Nat.add_comm]
    · intro i hi
      cases i with
      | zero => exact ⟨[], F0, Fs, rfl, (Nat.zero_mul L).symm, l0, p0⟩
      | succ i =>
        obtain ⟨pre, Fv, rest, e, lp, lv, pv⟩ := ps i (Nat.lt_of_succ_lt_succ hi)
        refine ⟨F0 ++ pre, Fv, rest, ?_, ?_, lv, pv⟩
        · rw [e, Found.Pnp1722.app_assoc']
        · rw [Found.Pnp1674.len_appL, l0, lp, Nat.succ_mul, Nat.add_comm]

theorem inc_nth : forall (l : List Nat) (i : Nat), IncL l -> i + 1 < l.length -> nthN l i < nthN l (i + 1)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: [], _, _, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | _ :: _ :: _, 0, hl, _ => hl.1
  | _ :: b :: l, i + 1, hl, h => inc_nth (b :: l) i hl.2 (Nat.lt_of_succ_lt_succ h)

end Found.Pnp1726

#print axioms Found.Pnp1726.mem_nth
#print axioms Found.Pnp1726.ex_itemsI
#print axioms Found.Pnp1726.inc_nth
