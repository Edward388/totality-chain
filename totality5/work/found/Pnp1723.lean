/-
  T330 piece 1723. found/Pnp1723 -- choosing the honest items node by node (route (a)-2, PNP_MAP note 91
  progress 372, completeness step H6v-3): the record fields of an honest item are given by an existence
  statement (recs_honR, Pnp1707), so the item list is built by induction on the node list l instead of
  as a function: when every node v of l has some field list Fv of L fields of width W with a property
  Pr v Fv, there is one field list Fs of |l| L fields of width W in which every node v of l has an item:
  Fs = pre ++ (Fv ++ rest) with |pre| a multiple of L and Pr v Fv (ex_items). No choice is used: the
  witnesses are combined by recursion on l.

  ex_items.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1722

namespace Found.Pnp1723

set_option autoImplicit false

open Found.Pnp1653 (AllW)
open Found.Pnp1679 (MemN)

theorem ex_items (W L : Nat) (Pr : Nat -> List (List Bool) -> Prop) :
    forall l : List Nat, (forall v, MemN v l -> Exists fun Fv : List (List Bool) => Fv.length = L /\ AllW W Fv /\ Pr v Fv) ->
    Exists fun Fs : List (List Bool) => Fs.length = l.length * L /\ AllW W Fs /\
      forall v, MemN v l -> Exists fun pre : List (List Bool) => Exists fun Fv : List (List Bool) =>
        Exists fun rest : List (List Bool) => Exists fun i : Nat =>
          Fs = pre ++ (Fv ++ rest) /\ pre.length = i * L /\ Fv.length = L /\ Pr v Fv
  | [], _ => ⟨[], (Nat.zero_mul L).symm, trivial, fun _ h => nomatch h⟩
  | x :: l, h => by
    obtain ⟨F0, l0, w0, p0⟩ := h x (Or.inl rfl)
    obtain ⟨Fs, ls, ws, ps⟩ := ex_items W L Pr l (fun v hv => h v (Or.inr hv))
    refine ⟨F0 ++ Fs, ?_, Found.Pnp1674.allW_app W _ _ w0 ws, ?_⟩
    · rw [Found.Pnp1674.len_appL, l0, ls]
      show L + l.length * L = (l.length + 1) * L
      rw [Nat.succ_mul, Nat.add_comm]
    · intro v hv
      cases hv with
      | inl e => rw [<- e]; exact ⟨[], F0, Fs, 0, rfl, (Nat.zero_mul L).symm, l0, p0⟩
      | inr hv' =>
        obtain ⟨pre, Fv, rest, i, e, lp, lv, pv⟩ := ps v hv'
        refine ⟨F0 ++ pre, Fv, rest, i + 1, ?_, ?_, lv, pv⟩
        · rw [e, Found.Pnp1722.app_assoc']
        · rw [Found.Pnp1674.len_appL, l0, lp, Nat.succ_mul, Nat.add_comm]

end Found.Pnp1723

#print axioms Found.Pnp1723.ex_items
