/-
  T330 piece 139. found/Pnp139 -- restricting a matching decision tree by a matching (proof
  complexity ladder, step 3: bounded-depth Frege).

  restr r t answers the queries of t that the matching r answers: a pigeon query i with
  (i, j) in r goes to the child labelled j (restrSel), otherwise it stays and keeps only the
  children whose hole is not used by r (restrLP); hole queries symmetrically. Proved:
    * optCase, bsel: the case splits used, with their equations;
    * lookP_some, lookP_none, lookH_some, lookH_none: what the lookups say about r;
    * sel_eq: under distinct labels, restrSel finds the restriction of the child with that label;
    * inch_restrLP, inch_restrLH, restrLP_inch, restrLH_inch: the kept children;
    * ht_restr: restriction does not raise the height.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp138

namespace Found.Pnp139

open Found.Pnp115 (anyL mem_cons_cases beq_eq beq_self)
open Found.Pnp116 (anyL_ex)
open Found.Pnp122 (anyL_false_all)
open Found.Pnp133 (ne_of_beq_false)
open Found.Pnp136 (MT MTL brs ht htL InCh mx mx_l mx_r mx_lub inch_ht)

def optCase (o : Option Nat) (f : Nat -> MT) (d : MT) : MT := match o with
  | some j => f j
  | none => d

def bsel {α : Type} (b : Bool) (x y : α) : α := match b with
  | true => x
  | false => y

theorem bsel_true {α : Type} (x y : α) : bsel true x y = x := rfl
theorem bsel_false {α : Type} (x y : α) : bsel false x y = y := rfl

def lookP (i : Nat) : List (Nat × Nat) -> Option Nat
  | [] => none
  | x :: r => match Nat.beq x.1 i with
    | true => some x.2
    | false => lookP i r

def lookH (j : Nat) : List (Nat × Nat) -> Option Nat
  | [] => none
  | x :: r => match Nat.beq x.2 j with
    | true => some x.1
    | false => lookH j r

def usedP (r : List (Nat × Nat)) (i : Nat) : Bool := anyL (fun x : Nat × Nat => Nat.beq x.1 i) r
def usedH (r : List (Nat × Nat)) (j : Nat) : Bool := anyL (fun x : Nat × Nat => Nat.beq x.2 j) r

mutual
def restr (r : List (Nat × Nat)) : MT -> MT
  | .leaf b => .leaf b
  | .qp i ch => optCase (lookP i r) (fun j => restrSel r j ch) (.qp i (restrLP r ch))
  | .qh j ch => optCase (lookH j r) (fun i => restrSel r i ch) (.qh j (restrLH r ch))
def restrSel (r : List (Nat × Nat)) (a : Nat) : MTL -> MT
  | .nil => .leaf false
  | .cons b t rest => bsel (Nat.beq b a) (restr r t) (restrSel r a rest)
def restrLP (r : List (Nat × Nat)) : MTL -> MTL
  | .nil => .nil
  | .cons j t rest => bsel (usedH r j) (restrLP r rest) (.cons j (restr r t) (restrLP r rest))
def restrLH (r : List (Nat × Nat)) : MTL -> MTL
  | .nil => .nil
  | .cons i t rest => bsel (usedP r i) (restrLH r rest) (.cons i (restr r t) (restrLH r rest))
end

theorem lookP_some (i : Nat) : forall (r : List (Nat × Nat)) (j : Nat), lookP i r = some j -> (i, j) ∈ r
  | [], j, h => nomatch h
  | x :: r, j, h => by
    cases e : Nat.beq x.1 i with
    | true =>
      have h' : (match Nat.beq x.1 i with | true => some x.2 | false => lookP i r) = some j := h
      rw [e] at h'
      have hx : x.2 = j := Option.some.inj h'
      have ea : x.1 = i := beq_eq _ _ e
      have ex : (x.1, x.2) = (i, j) := by rw [ea, hx]
      rw [<- ex]
      exact List.Mem.head r
    | false =>
      have h' : (match Nat.beq x.1 i with | true => some x.2 | false => lookP i r) = some j := h
      rw [e] at h'
      exact List.Mem.tail x (lookP_some i r j h')

theorem lookP_none (i : Nat) : forall (r : List (Nat × Nat)), lookP i r = none -> forall x, x ∈ r -> Not (x.1 = i)
  | [], _, _, hx => nomatch hx
  | y :: r, h, x, hx => by
    cases e : Nat.beq y.1 i with
    | true =>
      have h' : (match Nat.beq y.1 i with | true => some y.2 | false => lookP i r) = none := h
      rw [e] at h'
      exact nomatch h'
    | false =>
      have h' : (match Nat.beq y.1 i with | true => some y.2 | false => lookP i r) = none := h
      rw [e] at h'
      cases mem_cons_cases hx with
      | inl q => rw [q]; exact ne_of_beq_false _ _ e
      | inr h2 => exact lookP_none i r h' x h2

theorem lookH_some (j : Nat) : forall (r : List (Nat × Nat)) (i : Nat), lookH j r = some i -> (i, j) ∈ r
  | [], i, h => nomatch h
  | x :: r, i, h => by
    cases e : Nat.beq x.2 j with
    | true =>
      have h' : (match Nat.beq x.2 j with | true => some x.1 | false => lookH j r) = some i := h
      rw [e] at h'
      have hx : x.1 = i := Option.some.inj h'
      have eb : x.2 = j := beq_eq _ _ e
      have ex : (x.1, x.2) = (i, j) := by rw [hx, eb]
      rw [<- ex]
      exact List.Mem.head r
    | false =>
      have h' : (match Nat.beq x.2 j with | true => some x.1 | false => lookH j r) = some i := h
      rw [e] at h'
      exact List.Mem.tail x (lookH_some j r i h')

theorem lookH_none (j : Nat) : forall (r : List (Nat × Nat)), lookH j r = none -> forall x, x ∈ r -> Not (x.2 = j)
  | [], _, _, hx => nomatch hx
  | y :: r, h, x, hx => by
    cases e : Nat.beq y.2 j with
    | true =>
      have h' : (match Nat.beq y.2 j with | true => some y.1 | false => lookH j r) = none := h
      rw [e] at h'
      exact nomatch h'
    | false =>
      have h' : (match Nat.beq y.2 j with | true => some y.1 | false => lookH j r) = none := h
      rw [e] at h'
      cases mem_cons_cases hx with
      | inl q => rw [q]; exact ne_of_beq_false _ _ e
      | inr h2 => exact lookH_none j r h' x h2

/-- With distinct labels (no later child with the same label), restrSel finds the child. -/
def Uniq : MTL -> Prop
  | .nil => True
  | .cons a _ rest => (forall t', Not (InCh a t' rest)) /\ Uniq rest

theorem sel_eq (r : List (Nat × Nat)) (a : Nat) (t : MT) : forall ch : MTL, Uniq ch -> InCh a t ch ->
    restrSel r a ch = restr r t
  | .nil, _, h => False.elim h
  | .cons b u rest, hu, h => by
    show bsel (Nat.beq b a) (restr r u) (restrSel r a rest) = restr r t
    cases h with
    | inl e =>
      rw [<- e.1, beq_self, e.2]
      try rfl
    | inr h2 =>
      cases eb : Nat.beq b a with
      | true =>
        have q : b = a := beq_eq _ _ eb
        rw [q] at hu
        exact absurd h2 (hu.1 t)
      | false => exact sel_eq r a t rest hu.2 h2

theorem inch_restrLP (r : List (Nat × Nat)) (j : Nat) (t : MT) (hj : usedH r j = false) :
    forall ch : MTL, InCh j t ch -> InCh j (restr r t) (restrLP r ch)
  | .nil, h => False.elim h
  | .cons b u rest, h => by
    show InCh j (restr r t) (bsel (usedH r b) (restrLP r rest) (.cons b (restr r u) (restrLP r rest)))
    cases h with
    | inl e =>
      rw [<- e.1, hj, <- e.2]
      exact Or.inl (And.intro rfl rfl)
    | inr h2 =>
      cases eb : usedH r b with
      | true => exact inch_restrLP r j t hj rest h2
      | false => exact Or.inr (inch_restrLP r j t hj rest h2)

theorem inch_restrLH (r : List (Nat × Nat)) (i : Nat) (t : MT) (hi : usedP r i = false) :
    forall ch : MTL, InCh i t ch -> InCh i (restr r t) (restrLH r ch)
  | .nil, h => False.elim h
  | .cons b u rest, h => by
    show InCh i (restr r t) (bsel (usedP r b) (restrLH r rest) (.cons b (restr r u) (restrLH r rest)))
    cases h with
    | inl e =>
      rw [<- e.1, hi, <- e.2]
      exact Or.inl (And.intro rfl rfl)
    | inr h2 =>
      cases eb : usedP r b with
      | true => exact inch_restrLH r i t hi rest h2
      | false => exact Or.inr (inch_restrLH r i t hi rest h2)

theorem restrLP_inch (r : List (Nat × Nat)) (j : Nat) (t' : MT) : forall ch : MTL, InCh j t' (restrLP r ch) ->
    Exists fun t => InCh j t ch /\ usedH r j = false /\ t' = restr r t
  | .nil, h => False.elim h
  | .cons b u rest, h => by
    have h' : InCh j t' (bsel (usedH r b) (restrLP r rest) (.cons b (restr r u) (restrLP r rest))) := h
    cases eb : usedH r b with
    | true =>
      rw [eb] at h'
      cases restrLP_inch r j t' rest h' with
      | intro t ht => exact Exists.intro t (And.intro (Or.inr ht.1) ht.2)
    | false =>
      rw [eb] at h'
      cases h' with
      | inl e =>
        rw [e.1]
        exact Exists.intro u (And.intro (Or.inl (And.intro rfl rfl)) (And.intro eb e.2))
      | inr h2 =>
        cases restrLP_inch r j t' rest h2 with
        | intro t ht => exact Exists.intro t (And.intro (Or.inr ht.1) ht.2)

theorem restrLH_inch (r : List (Nat × Nat)) (i : Nat) (t' : MT) : forall ch : MTL, InCh i t' (restrLH r ch) ->
    Exists fun t => InCh i t ch /\ usedP r i = false /\ t' = restr r t
  | .nil, h => False.elim h
  | .cons b u rest, h => by
    have h' : InCh i t' (bsel (usedP r b) (restrLH r rest) (.cons b (restr r u) (restrLH r rest))) := h
    cases eb : usedP r b with
    | true =>
      rw [eb] at h'
      cases restrLH_inch r i t' rest h' with
      | intro t ht => exact Exists.intro t (And.intro (Or.inr ht.1) ht.2)
    | false =>
      rw [eb] at h'
      cases h' with
      | inl e =>
        rw [e.1]
        exact Exists.intro u (And.intro (Or.inl (And.intro rfl rfl)) (And.intro eb e.2))
      | inr h2 =>
        cases restrLH_inch r i t' rest h2 with
        | intro t ht => exact Exists.intro t (And.intro (Or.inr ht.1) ht.2)

mutual
theorem ht_restr (r : List (Nat × Nat)) : forall t : MT, ht (restr r t) <= ht t
  | .leaf _ => Nat.le_refl 0
  | .qp i ch => by
    show ht (optCase (lookP i r) (fun j => restrSel r j ch) (.qp i (restrLP r ch))) <= htL ch + 1
    cases lookP i r with
    | some j => exact Nat.le_trans (ht_sel r j ch) (Nat.le_succ _)
    | none => exact Nat.succ_le_succ (ht_LP r ch)
  | .qh j ch => by
    show ht (optCase (lookH j r) (fun i => restrSel r i ch) (.qh j (restrLH r ch))) <= htL ch + 1
    cases lookH j r with
    | some i => exact Nat.le_trans (ht_sel r i ch) (Nat.le_succ _)
    | none => exact Nat.succ_le_succ (ht_LH r ch)
theorem ht_sel (r : List (Nat × Nat)) (a : Nat) : forall ch : MTL, ht (restrSel r a ch) <= htL ch
  | .nil => Nat.le_refl 0
  | .cons b t rest => by
    show ht (bsel (Nat.beq b a) (restr r t) (restrSel r a rest)) <= mx (ht t) (htL rest)
    cases Nat.beq b a with
    | true => exact Nat.le_trans (ht_restr r t) (mx_l _ _)
    | false => exact Nat.le_trans (ht_sel r a rest) (mx_r _ _)
theorem ht_LP (r : List (Nat × Nat)) : forall ch : MTL, htL (restrLP r ch) <= htL ch
  | .nil => Nat.le_refl 0
  | .cons j t rest => by
    show htL (bsel (usedH r j) (restrLP r rest) (.cons j (restr r t) (restrLP r rest))) <= mx (ht t) (htL rest)
    cases usedH r j with
    | true => exact Nat.le_trans (ht_LP r rest) (mx_r _ _)
    | false =>
      exact mx_lub _ _ _ (Nat.le_trans (ht_restr r t) (mx_l _ _)) (Nat.le_trans (ht_LP r rest) (mx_r _ _))
theorem ht_LH (r : List (Nat × Nat)) : forall ch : MTL, htL (restrLH r ch) <= htL ch
  | .nil => Nat.le_refl 0
  | .cons i t rest => by
    show htL (bsel (usedP r i) (restrLH r rest) (.cons i (restr r t) (restrLH r rest))) <= mx (ht t) (htL rest)
    cases usedP r i with
    | true => exact Nat.le_trans (ht_LH r rest) (mx_r _ _)
    | false =>
      exact mx_lub _ _ _ (Nat.le_trans (ht_restr r t) (mx_l _ _)) (Nat.le_trans (ht_LH r rest) (mx_r _ _))
end

end Found.Pnp139

#print axioms Found.Pnp139.bsel_true
#print axioms Found.Pnp139.bsel_false
#print axioms Found.Pnp139.lookP_some
#print axioms Found.Pnp139.lookP_none
#print axioms Found.Pnp139.lookH_some
#print axioms Found.Pnp139.lookH_none
#print axioms Found.Pnp139.sel_eq
#print axioms Found.Pnp139.inch_restrLP
#print axioms Found.Pnp139.inch_restrLH
#print axioms Found.Pnp139.restrLP_inch
#print axioms Found.Pnp139.restrLH_inch
#print axioms Found.Pnp139.ht_restr
#print axioms Found.Pnp139.ht_sel
#print axioms Found.Pnp139.ht_LP
#print axioms Found.Pnp139.ht_LH
