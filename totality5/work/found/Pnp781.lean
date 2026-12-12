/-
  T330 piece 781. found/Pnp781 -- the diagonal step of Lemma 2.2 (route (a)-2, step (ix-4): the
  hierarchy part of the PPST argument reduced to a simulation property).

  Let Sim be a language that simulates the class S on coded inputs: for every L in S there is a
  code c and a length N such that Sim agrees with L on every input of length at least N that
  starts with c (sim_on; the length allows the simulation to fit the time bound). Then the flipped
  language !Sim is not in S (diag_out): on c padded with N zeros it would equal its own negation.
  If moreover !Sim is a linear Pi_2 language, Pnp776.ppst_sep applies with hier discharged
  (ppst_sep2). What remains of Lemma 2.2 is to build such a Sim inside linear Pi_2 (a linear
  overhead simulation of the indexed Sigma_2 machines, by the run-record check of Pnp773).
    * Pref, pref_app, len_pad, not_self, diag_out, ppst_sep2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp776
import found.Pnp777

namespace Found.Pnp781

open Found.Pnp767 (InDLIN InNLIN)
open Found.Pnp768 (InPi2LIN)
open Found.Pnp776 (ppst_sep)

/-- c is a prefix of x. -/
def Pref : List Bool -> List Bool -> Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: c, b :: x => a = b /\ Pref c x

theorem pref_app : forall c z : List Bool, Pref c (c ++ z)
  | [], _ => True.intro
  | _ :: c, z => And.intro rfl (pref_app c z)

theorem len_pad : forall (c : List Bool) (N : Nat), N <= (c ++ Found.Pnp777.zs N).length
  | [], N => Nat.le_of_eq (Found.Pnp777.len_zs N).symm
  | _ :: c, N => Nat.le_succ_of_le (len_pad c N)

theorem not_self (b : Bool) (h : (!b) = b) : False := by
  cases b with
  | true => exact Bool.noConfusion h
  | false => exact Bool.noConfusion h

/-- The flipped simulator is outside the simulated class. -/
theorem diag_out (S : (List Bool -> Bool) -> Prop) (Sim : List Bool -> Bool)
    (sim_on : forall L, S L -> Exists fun c => Exists fun N : Nat =>
      forall x, Pref c x -> N <= x.length -> Sim x = L x) :
    Not (S (fun x => !(Sim x))) := fun hS =>
  match sim_on _ hS with
  | ⟨c, N, hc⟩ => not_self _ (hc (c ++ Found.Pnp777.zs N) (pref_app c _) (len_pad c N)).symm

/-- The PPST separation from the simulation step and a linear Pi_2 simulator. -/
theorem ppst_sep2 (S : (List Bool -> Bool) -> Prop) (sim : forall L, InDLIN L -> S L)
    (Sim : List Bool -> Bool) (sim_on : forall L, S L -> Exists fun c => Exists fun N : Nat =>
      forall x, Pref c x -> N <= x.length -> Sim x = L x)
    (hpi : InPi2LIN (fun x => !(Sim x))) : Not (forall L, InNLIN L -> InDLIN L) :=
  ppst_sep S sim ⟨_, hpi, diag_out S Sim sim_on⟩

end Found.Pnp781

#print axioms Found.Pnp781.pref_app
#print axioms Found.Pnp781.len_pad
#print axioms Found.Pnp781.not_self
#print axioms Found.Pnp781.diag_out
#print axioms Found.Pnp781.ppst_sep2
