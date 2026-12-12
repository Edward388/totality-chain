/-
  T330 piece 899. found/Pnp899 -- the Karp--Lipton swap for circuits (route (a)-3: for a circuit
  V whose inputs below n are the witness z and whose inputs from n on are y, "for every y there is
  z with V(z, y)" is equivalent to "there is a candidate c such that for every y the greedy input
  built with the decisions of c satisfies V with y fixed", provided some candidate decides
  satisfiability of circuits correctly).

  fixAbove n y fixes every input j >= n to y j. The circuit with y fixed depends only on its
  inputs below n (dep_fix), and its value at a is V at the merge of y above n and a below n
  (ev_fix). With greedy_circ (Pnp896) and kl_swap (Pnp893) this gives kl_circ.
    * fixAbove, glue; mrg_fixAbove, ev_fix, glue_eq, dep_fix, kl_circ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp896
import found.Pnp893

namespace Found.Pnp899

open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp863 (hwC mrg mrgI evalC_hw)
open Found.Pnp836 (accC_congr)
open Found.Pnp890 (gA)
open Found.Pnp896 (rsC evO law_circ cg_circ)

def fixAbove (n : Nat) (y : Nat -> Bool) (j : Nat) : Option Bool :=
  match Nat.blt j n with
  | true => none
  | false => some (y j)

/-- The input that is a below n and y from n on. -/
def glue (n : Nat) (a y : Nat -> Bool) (j : Nat) : Bool :=
  match Nat.blt j n with
  | true => a j
  | false => y j

theorem mrg_fixAbove (n : Nat) (y a : Nat -> Bool) (j : Nat) : mrg (fixAbove n y) a j = glue n a y j := by
  show mrgI (fixAbove n y j) (a j) = glue n a y j
  unfold fixAbove glue
  cases Nat.blt j n with
  | true => rfl
  | false => rfl

theorem ev_fix (o n : Nat) (V : Circ) (y a : Nat -> Bool) :
    evO o (hwC (fixAbove n y) V) a = rdW (evalC (glue n a y) V) o := by
  show rdW (evalC a (hwC (fixAbove n y) V)) o = _
  rw [evalC_hw]
  exact congrArg (fun v => rdW v o) (accC_congr _ _ (mrg_fixAbove n y a) [] V)

theorem glue_eq (n : Nat) (a a' y : Nat -> Bool) (h : forall j, j < n -> a j = a' j) (j : Nat) :
    glue n a y j = glue n a' y j := by
  unfold glue
  cases e : Nat.blt j n with
  | true => exact h j (Nat.le_of_ble_eq_true e)
  | false => rfl

theorem dep_fix (o n : Nat) (V : Circ) (y a a' : Nat -> Bool) (h : forall j, j < n -> a j = a' j) :
    evO o (hwC (fixAbove n y) V) a = evO o (hwC (fixAbove n y) V) a' := by
  rw [ev_fix, ev_fix]
  exact congrArg (fun v => rdW v o) (accC_congr _ _ (glue_eq n a a' y h) [] V)

theorem kl_circ {Cand : Type} (o n : Nat) (V : Circ) (sem : Cand -> Circ -> Bool)
    (good : Exists fun c : Cand => (forall C, sem c C = true -> Exists fun a => evO o C a = true) /\
      (forall C a, evO o C a = true -> sem c C = true)) :
    (forall y : Nat -> Bool, Exists fun a => rdW (evalC (glue n a y) V) o = true) <->
      Exists fun c : Cand => forall y : Nat -> Bool,
        evO o (hwC (fixAbove n y) V) (gA rsC (sem c) (hwC (fixAbove n y) V)) = true := by
  have K := Found.Pnp893.kl_swap rsC (evO o) (fun C k b a => law_circ o C k b a) (fun C a a' h => cg_circ o C a a' h)
    sem good (fun y => hwC (fixAbove n y) V) n (fun y a a' h => dep_fix o n V y a a' h)
  constructor
  · intro h
    exact K.1 (fun y => match h y with
      | ⟨a, ha⟩ => ⟨a, (ev_fix o n V y a).trans ha⟩)
  · intro h y
    match K.2 h y with
    | ⟨a, ha⟩ => exact ⟨a, (ev_fix o n V y a).symm.trans ha⟩

end Found.Pnp899

#print axioms Found.Pnp899.mrg_fixAbove
#print axioms Found.Pnp899.ev_fix
#print axioms Found.Pnp899.glue_eq
#print axioms Found.Pnp899.dep_fix
#print axioms Found.Pnp899.kl_circ
