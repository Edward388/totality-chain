/-
  T330 piece 351. found/Pnp351 -- the code extends rho and changes only the term's variables
  (route W, algorithmic side: fourteenth piece toward satisfiability of bounded-depth circuits; the
  code rho sigma of Razborov's encoding is an extension of rho on the block's variables).

  If rho does not falsify the term t, then rho extended by trueL t extends rho
  (ext_trueL): every variable of t already set by rho has its literal's value. A variable outside t
  keeps its value (updL_out).
    * opp_false, or_false_l, or_false_r, notF_lits, ext_trueL, updL_out.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp350

namespace Found.Pnp351

open Found.Pnp327 (upd upd_other)
open Found.Pnp335 (Ext)
open Found.Pnp337 (Term)
open Found.Pnp339 (litF falsT vs opp)
open Found.Pnp344 (updL)
open Found.Pnp350 (trueL updL_val mem_trueL trueL_mem)
open Found.Pnp115 (mem_cons_cases)

theorem opp_false : forall b s : Bool, opp b s = false -> b = s
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => nomatch h
  | false, true, h => nomatch h

theorem or_false_l : forall x y : Bool, (x || y) = false -> x = false
  | false, _, _ => rfl
  | true, _, h => nomatch h

theorem or_false_r : forall x y : Bool, (x || y) = false -> y = false
  | _, false, _ => rfl
  | false, true, h => nomatch h
  | true, true, h => nomatch h

/-- A term not falsified by rho has every literal not falsified. -/
theorem notF_lits (rho : Nat -> Option Bool) : forall t : Term, falsT rho t = false ->
    forall l, l ∈ t -> litF rho l = false
  | [], _, _, hl => nomatch hl
  | m :: t, h, l, hl => by
    have h' : (litF rho m || falsT rho t) = false := h
    cases mem_cons_cases hl with
    | inl e => rw [e]; exact or_false_l _ _ h'
    | inr hl' => exact notF_lits rho t (or_false_r _ _ h') l hl'

theorem ext_trueL (rho : Nat -> Option Bool) (t : Term) (hf : falsT rho t = false) :
    Ext rho (updL rho (trueL t)) := by
  intro w b hw
  refine updL_val w b (trueL t) rho (fun x hx ex => ?_) (Or.inr hw)
  obtain ⟨l, hl, e⟩ := trueL_mem t x hx
  have ex' : l.2 = w := by rw [e] at ex; exact ex
  rw [e]
  show l.1 = b
  have hlf : litF rho l = false := notF_lits rho t hf l hl
  have hlf' : (match rho l.2 with
    | none => false
    | some b => opp b l.1) = false := hlf
  have hw' : rho l.2 = some b := by rw [ex']; exact hw
  rw [hw'] at hlf'
  exact (opp_false b l.1 hlf').symm

theorem updL_out (w : Nat) : forall (p : List (Nat × Bool)) (rho : Nat -> Option Bool),
    (forall x, x ∈ p -> Nat.beq w x.1 = false) -> updL rho p w = rho w
  | [], _, _ => rfl
  | (v, c) :: p, rho, h => by
    show updL (upd rho v c) p w = rho w
    rw [updL_out w p (upd rho v c) (fun x hx => h x (List.Mem.tail _ hx))]
    exact upd_other rho v w c (h (v, c) (List.Mem.head _))

end Found.Pnp351

#print axioms Found.Pnp351.opp_false
#print axioms Found.Pnp351.or_false_l
#print axioms Found.Pnp351.or_false_r
#print axioms Found.Pnp351.notF_lits
#print axioms Found.Pnp351.ext_trueL
#print axioms Found.Pnp351.updL_out
