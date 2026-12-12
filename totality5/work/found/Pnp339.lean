/-
  T330 piece 339. found/Pnp339 -- decision trees and the canonical decision tree of a DNF under a
  partial assignment (route W, algorithmic side: second piece toward satisfiability of
  bounded-depth circuits; the tree of the switching lemma).

  A decision tree queries a variable and continues in the branch of its value (DT, evalDT). The
  query of a list of variables (qry k vs rho) asks, in order, each variable of vs that rho leaves
  unassigned, and at the end continues with k applied to the extended assignment. The canonical
  tree of a DNF D under rho (ct) skips the terms falsified by rho; at the first term t that is not,
  it queries the variables of t, answers 1 if the extended assignment makes t true, and otherwise
  continues with the remaining terms. Proved:
    * qry_eval: for a total assignment a consistent with rho, the query tree evaluates as k at an
      extension of rho consistent with a that assigns every variable of vs;
    * falsT_sound: a term falsified by rho is false under every a consistent with rho;
    * term_agree: a term whose variables are all assigned by rho has the same value under a and
      under rho read as a total assignment;
    * ct_eval: the canonical tree computes the DNF on every a consistent with rho.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp337
import found.Pnp115

namespace Found.Pnp339

open Found.RootComp (Lit evalLit)
open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (Cons cons_upd beq_eq ext)
open Found.Pnp337 (Term DNF evalTerm evalDNF)
open Found.Pnp115 (mem_cons_cases)

/-- Decision trees: a leaf with a value, or a query of a variable (false branch, true branch). -/
inductive DT : Type where
  | leaf : Bool -> DT
  | node : Nat -> DT -> DT -> DT

def evalDT (a : Nat -> Bool) : DT -> Bool
  | .leaf b => b
  | .node v l r => match a v with
    | true => evalDT a r
    | false => evalDT a l

/-- Query, in order, the variables of vs left unassigned by rho, then continue with k. -/
def qry (k : (Nat -> Option Bool) -> DT) : List Nat -> (Nat -> Option Bool) -> DT
  | [], rho => k rho
  | v :: vs, rho => match rho v with
    | some _ => qry k vs rho
    | none => .node v (qry k vs (upd rho v false)) (qry k vs (upd rho v true))

/-- The variables of a term. -/
def vs : Term -> List Nat
  | [] => []
  | l :: t => l.2 :: vs t

/-- The two values differ. -/
def opp : Bool -> Bool -> Bool
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

/-- The literal is falsified by rho. -/
def litF (rho : Nat -> Option Bool) (l : Lit) : Bool :=
  match rho l.2 with
  | none => false
  | some b => opp b l.1

/-- Some literal of the term is falsified by rho. -/
def falsT (rho : Nat -> Option Bool) : Term -> Bool
  | [] => false
  | l :: t => litF rho l || falsT rho t

/-- The canonical decision tree of a DNF under rho. -/
def ct : DNF -> (Nat -> Option Bool) -> DT
  | [], _ => .leaf false
  | t :: D, rho => match falsT rho t with
    | true => ct D rho
    | false => qry (fun r => match evalTerm (ext r) t with
        | true => .leaf true
        | false => ct D r) (vs t) rho

/-- The variable is assigned by rho. -/
def Asg (rho : Nat -> Option Bool) (v : Nat) : Prop := Exists fun b => rho v = some b

theorem asg_upd (rho : Nat -> Option Bool) (v w : Nat) (b : Bool) (h : Asg rho w) : Asg (upd rho v b) w := by
  cases e : Nat.beq w v with
  | true => rw [beq_eq w v e]; exact ⟨b, upd_same rho v b⟩
  | false =>
    show Exists fun c => upd rho v b w = some c
    rw [upd_other rho v w b e]; exact h

theorem qry_eval (a : Nat -> Bool) (k : (Nat -> Option Bool) -> DT) (c : Bool) :
    forall (l : List Nat) (rho : Nat -> Option Bool), Cons a rho ->
      (forall r, Cons a r -> (forall w, Asg rho w -> Asg r w) -> (forall v, v ∈ l -> Asg r v) ->
        evalDT a (k r) = c) ->
      evalDT a (qry k l rho) = c
  | [], rho, hc, H => H rho hc (fun _ h => h) (fun _ hv => by cases hv)
  | v :: l, rho, hc, H => by
    have e : qry k (v :: l) rho = (match rho v with
        | some _ => qry k l rho
        | none => .node v (qry k l (upd rho v false)) (qry k l (upd rho v true))) := rfl
    rw [e]
    cases hr : rho v with
    | some b =>
      exact qry_eval a k c l rho hc (fun r h1 h2 h3 => H r h1 h2 (fun w hw =>
        (mem_cons_cases hw).elim (fun ew => by rw [ew]; exact h2 v ⟨b, hr⟩) (h3 w)))
    | none =>
      show (match a v with
        | true => evalDT a (qry k l (upd rho v true))
        | false => evalDT a (qry k l (upd rho v false))) = c
      cases ha : a v with
      | true =>
        exact qry_eval a k c l (upd rho v true) (cons_upd a rho v true hc ha) (fun r h1 h2 h3 =>
          H r h1 (fun w hw => h2 w (asg_upd rho v w true hw)) (fun w hw =>
            (mem_cons_cases hw).elim (fun ew => by rw [ew]; exact h2 v ⟨true, upd_same rho v true⟩) (h3 w)))
      | false =>
        exact qry_eval a k c l (upd rho v false) (cons_upd a rho v false hc ha) (fun r h1 h2 h3 =>
          H r h1 (fun w hw => h2 w (asg_upd rho v w false hw)) (fun w hw =>
            (mem_cons_cases hw).elim (fun ew => by rw [ew]; exact h2 v ⟨false, upd_same rho v false⟩) (h3 w)))

theorem and_false' : forall x : Bool, (x && false) = false
  | true => rfl
  | false => rfl

theorem litF_none (rho : Nat -> Option Bool) (s : Bool) (v : Nat) (e : rho v = none) :
    litF rho (s, v) = false := by
  show (match rho v with
    | none => false
    | some b => opp b s) = false
  rw [e]

theorem litF_some (rho : Nat -> Option Bool) (s : Bool) (v : Nat) (b : Bool) (e : rho v = some b) :
    litF rho (s, v) = opp b s := by
  show (match rho v with
    | none => false
    | some b => opp b s) = opp b s
  rw [e]

theorem litF_sound (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall l : Lit, litF rho l = true -> evalLit a l = false
  | (s, v), h => by
    cases e : rho v with
    | none =>
      rw [litF_none rho s v e] at h
      cases h
    | some b =>
      have hav : a v = b := hc v b e
      rw [litF_some rho s v b e] at h
      cases s with
      | true =>
        show a v = false
        rw [hav]
        cases b with
        | true => cases h
        | false => rfl
      | false =>
        show (!(a v)) = false
        rw [hav]
        cases b with
        | true => rfl
        | false => cases h

theorem falsT_sound (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall t : Term, falsT rho t = true -> evalTerm a t = false
  | [], h => by cases h
  | l :: t, h => by
    show (evalLit a l && evalTerm a t) = false
    cases e : litF rho l with
    | true => rw [litF_sound a rho hc l e]; rfl
    | false =>
      have h' : (false || falsT rho t) = true := by rw [← e]; exact h
      rw [falsT_sound a rho hc t h']
      exact and_false' _

theorem lit_agree (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall l : Lit, Asg rho l.2 -> evalLit a l = evalLit (ext rho) l
  | (s, v), ⟨b, e⟩ => by
    have hav : a v = b := hc v b e
    have hex : ext rho v = b := by
      show (match rho v with
        | some b => b
        | none => false) = b
      rw [e]
    cases s with
    | true =>
      show a v = ext rho v
      rw [hav, hex]
    | false =>
      show (!(a v)) = !(ext rho v)
      rw [hav, hex]

theorem term_agree (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall t : Term, (forall v, v ∈ vs t -> Asg rho v) -> evalTerm a t = evalTerm (ext rho) t
  | [], _ => rfl
  | l :: t, h => by
    show (evalLit a l && evalTerm a t) = (evalLit (ext rho) l && evalTerm (ext rho) t)
    rw [lit_agree a rho hc l (h l.2 (List.Mem.head _)),
      term_agree a rho hc t (fun v hv => h v (List.Mem.tail _ hv))]

/-- The canonical decision tree computes the DNF on every assignment consistent with rho. -/
theorem ct_eval (a : Nat -> Bool) : forall (D : DNF) (rho : Nat -> Option Bool), Cons a rho ->
    evalDT a (ct D rho) = evalDNF a D
  | [], _, _ => rfl
  | t :: D, rho, hc => by
    have e : ct (t :: D) rho = (match falsT rho t with
      | true => ct D rho
      | false => qry (fun r => match evalTerm (ext r) t with
          | true => .leaf true
          | false => ct D r) (vs t) rho) := rfl
    rw [e]
    show _ = (evalTerm a t || evalDNF a D)
    cases hf : falsT rho t with
    | true =>
      show evalDT a (ct D rho) = (evalTerm a t || evalDNF a D)
      rw [ct_eval a D rho hc, falsT_sound a rho hc t hf]
      rfl
    | false =>
      exact qry_eval a _ _ (vs t) rho hc (fun r h1 _ h3 => by
        have ag := term_agree a r h1 t h3
        cases hv : evalTerm (ext r) t with
        | true =>
          show true = (evalTerm a t || evalDNF a D)
          rw [ag, hv]
          rfl
        | false =>
          show evalDT a (ct D r) = (evalTerm a t || evalDNF a D)
          rw [ct_eval a D r h1, ag, hv]
          rfl)

end Found.Pnp339

#print axioms Found.Pnp339.DT
#print axioms Found.Pnp339.evalDT
#print axioms Found.Pnp339.qry
#print axioms Found.Pnp339.vs
#print axioms Found.Pnp339.opp
#print axioms Found.Pnp339.litF
#print axioms Found.Pnp339.litF_none
#print axioms Found.Pnp339.litF_some
#print axioms Found.Pnp339.falsT
#print axioms Found.Pnp339.ct
#print axioms Found.Pnp339.Asg
#print axioms Found.Pnp339.asg_upd
#print axioms Found.Pnp339.qry_eval
#print axioms Found.Pnp339.and_false'
#print axioms Found.Pnp339.litF_sound
#print axioms Found.Pnp339.falsT_sound
#print axioms Found.Pnp339.lit_agree
#print axioms Found.Pnp339.term_agree
#print axioms Found.Pnp339.ct_eval
