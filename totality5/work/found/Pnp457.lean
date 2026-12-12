/-
  T330 piece 457. found/Pnp457 -- the circuit of one region (route W, algorithmic side: the depth
  reduction of Impagliazzo, Matthews and Paturi 2012, Lemma 3.4).

  For a layered circuit f all of whose leaves are DNFs, a restriction rho and a region pm of the
  switching algorithm run on the leaf list lvD f, regC k f rho pm replaces the leaves of f in order
  by the outputs regOut (Pnp455): CNFs of width at most k and constants. On every assignment
  consistent with rho that lies in the region, regC k f rho pm has the value of f (regC_ev). With
  Pnp451.cover every assignment consistent with rho lies in some region, so f agrees on the
  restriction with one of the region circuits, picked by the region of the assignment.
    * regC, app_nil', regC_ev, cover_ev.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp456
import found.Pnp329
import found.Pnp337
import found.Pnp383
import found.Pnp385
import found.Pnp446
import found.Pnp451
import found.Pnp455

namespace Found.Pnp457

open Found.Pnp329 (Cons)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp383 (LC evC)
open Found.Pnp385 (lvD)
open Found.Pnp446 (regs)
open Found.Pnp451 (InReg cover)
open Found.Pnp455 (regOut reg_out)
open Found.Pnp456 (AllD subL sub_ev)

/-- The circuit of the region pm. -/
def regC (k : Nat) (f : LC) (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool) : LC :=
  (subL f (regOut k (lvD f) rho pm.1 pm.2)).1

theorem app_nil' {α : Type} : forall l : List α, l ++ [] = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (app_nil' l)

/-- On the region the region circuit has the value of f. -/
theorem regC_ev (k : Nat) (a : Nat -> Bool) (f : LC) (hf : AllD f) (rho : Nat -> Option Bool)
    (pm : List (Nat × Bool) × List Bool) (hc : Cons a rho) (hr : InReg k a (lvD f) rho pm) :
    evC a (regC k f rho pm) = evC a f := by
  have h := sub_ev a f (regOut k (lvD f) rho pm.1 pm.2) [] hf (reg_out k a (lvD f) rho pm hc hr)
  rw [app_nil'] at h
  exact h.1

/-- Every assignment consistent with rho is evaluated correctly by the circuit of its region. -/
theorem cover_ev (k : Nat) (a : Nat -> Bool) (f : LC) (hf : AllD f) (rho : Nat -> Option Bool)
    (hc : Cons a rho) :
    Exists fun pm => pm ∈ regs k (lvD f) rho /\ InReg k a (lvD f) rho pm /\ evC a (regC k f rho pm) = evC a f := by
  obtain ⟨pm, hm, hr⟩ := cover k a (lvD f) rho hc
  exact ⟨pm, hm, hr, regC_ev k a f hf rho pm hc hr⟩

end Found.Pnp457

#print axioms Found.Pnp457.app_nil'
#print axioms Found.Pnp457.regC_ev
#print axioms Found.Pnp457.cover_ev
