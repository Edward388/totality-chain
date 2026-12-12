/-
  T330 piece 785. found/Pnp785 -- witnesses from extension deciders (route (a)-3: the
  search-to-decision step of Karp-Lipton, as a function).

  Ext V m u p: some continuation w of the prefix p to length m makes V u (p ++ w) true. If dec
  answers Ext correctly on every prefix, greedy dec u p k extends p bit by bit (true when dec
  says the extension by true still extends) and returns a witness whenever p extends
  (greedy_ok). Composing a decision circuit for Ext m times gives a witness circuit of size m
  times larger: the WitC hypothesis of Pnp783 from decision circuits.
    * Ext, greedy; app_nil', app_cons', len_app1, greedy_ok, greedy_wit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp4

namespace Found.Pnp785

def Ext (V : List Bool -> List Bool -> Bool) (m : Nat) (u p : List Bool) : Prop :=
  Exists fun w : List Bool => p.length + w.length = m /\ V u (p ++ w) = true

def greedy (dec : List Bool -> List Bool -> Bool) (u : List Bool) : List Bool -> Nat -> List Bool
  | p, 0 => p
  | p, k + 1 => match dec u (p ++ [true]) with
    | true => greedy dec u (p ++ [true]) k
    | false => greedy dec u (p ++ [false]) k

theorem app_nil' : forall p : List Bool, p ++ [] = p
  | [] => rfl
  | a :: p => congrArg (List.cons a) (app_nil' p)

theorem app_cons' : forall (p : List Bool) (b : Bool) (w : List Bool), p ++ b :: w = (p ++ [b]) ++ w
  | [], _, _ => rfl
  | a :: p, b, w => congrArg (List.cons a) (app_cons' p b w)

theorem len_app1 : forall (p : List Bool) (b : Bool), (p ++ [b]).length = p.length + 1
  | [], _ => rfl
  | _ :: p, b => congrArg Nat.succ (len_app1 p b)

theorem greedy_ok (V : List Bool -> List Bool -> Bool) (m : Nat) (dec : List Bool -> List Bool -> Bool)
    (u : List Bool) (hd : forall q, dec u q = true <-> Ext V m u q) :
    forall (k : Nat) (p : List Bool), p.length + k = m -> Ext V m u p -> V u (greedy dec u p k) = true
  | 0, p, hl, ⟨w, hw, hv⟩ => by
    cases w with
    | nil =>
      show V u p = true
      rw [app_nil'] at hv
      exact hv
    | cons b w' =>
      rw [<- hl] at hw
      exact absurd hw (fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _))
        (Nat.le_of_eq e)))
  | k + 1, p, hl, ⟨w, hw, hv⟩ => by
    have hl1 : forall b, (p ++ [b]).length + k = m := fun b => by
      rw [len_app1, Nat.add_right_comm, Nat.add_assoc]; exact hl
    show V u (match dec u (p ++ [true]) with
      | true => greedy dec u (p ++ [true]) k
      | false => greedy dec u (p ++ [false]) k) = true
    cases e : dec u (p ++ [true]) with
    | true => exact greedy_ok V m dec u hd k _ (hl1 true) ((hd _).1 e)
    | false =>
      refine greedy_ok V m dec u hd k _ (hl1 false) ?_
      cases w with
      | nil =>
        have hw' : p.length = p.length + (k + 1) := hw.trans hl.symm
        exact absurd hw' (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k))
          (Nat.le_of_eq h.symm)))
      | cons b w' =>
        have hext : Ext V m u (p ++ [b]) := ⟨w', by
            rw [len_app1, Nat.add_right_comm]
            exact hw, by rw [<- app_cons']; exact hv⟩
        cases b with
        | false => exact hext
        | true =>
          rw [(hd _).2 hext] at e
          exact Bool.noConfusion e

/-- From the empty prefix: a witness whenever one exists. -/
theorem greedy_wit (V : List Bool -> List Bool -> Bool) (m : Nat) (dec : List Bool -> List Bool -> Bool)
    (u : List Bool) (hd : forall q, dec u q = true <-> Ext V m u q)
    (h : Exists fun z : List Bool => z.length = m /\ V u z = true) : V u (greedy dec u [] m) = true :=
  match h with
  | ⟨z, hz, hv⟩ => greedy_ok V m dec u hd m [] (Nat.zero_add m) ⟨z, (Nat.zero_add _).trans hz, hv⟩

end Found.Pnp785

#print axioms Found.Pnp785.app_nil'
#print axioms Found.Pnp785.app_cons'
#print axioms Found.Pnp785.len_app1
#print axioms Found.Pnp785.greedy_ok
#print axioms Found.Pnp785.greedy_wit
