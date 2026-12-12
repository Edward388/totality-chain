/-
  T330 piece 361. found/Pnp361 -- the multi-block decoder as a function (route W, algorithmic side:
  twenty-fourth piece toward satisfiability of bounded-depth circuits).

  dec D r I reads the code r block by block. For each entry (S, pi) of the side information I it
  finds the first term of D not falsified by r (Pnp349.firstNF), takes that term t and the rest D2
  of the DNF after it (splitAt), recovers the block's variables B = pick t S (Pnp353), frees them in
  r, writes the true answers pi, and goes on with D2. It returns the final state and the list of all
  block variables. The decoder only depends on r pointwise (dec_congr), which is what lets the
  induction of the next piece go through without function extensionality.
    * splitAt, splitAt_find;
    * updL_app;
    * dec, dec_nil, fin1, fin2, dec_fin, dec_congr, dec_cons.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp360

namespace Found.Pnp361

open Found.Pnp337 (Term DNF)
open Found.Pnp344 (updL)
open Found.Pnp349 (firstNF)
open Found.Pnp352 (clr)
open Found.Pnp353 (pick)
open Found.Pnp357 (updL_congr firstNF_congr clr_congr)

/-- The term at position i and the rest of the DNF after it. -/
def splitAt : DNF -> Nat -> Option (Term × DNF)
  | [], _ => none
  | t :: D, 0 => some (t, D)
  | _ :: D, i + 1 => splitAt D i

theorem splitAt_find (t : Term) (D2 : DNF) : forall D1 : DNF,
    splitAt (D1 ++ t :: D2) D1.length = some (t, D2)
  | [] => rfl
  | _ :: D1 => splitAt_find t D2 D1

/-- Writing a concatenation is writing one list after the other. -/
theorem updL_app : forall (p1 p2 : List (Nat × Bool)) (rho : Nat -> Option Bool),
    updL rho (p1 ++ p2) = updL (updL rho p1) p2
  | [], _, _ => rfl
  | (v, b) :: p1, p2, rho => updL_app p1 p2 (Found.Pnp327.upd rho v b)

/-- The multi-block decoder: final state and all block variables. -/
def dec : DNF -> (Nat -> Option Bool) -> List (List Nat × List (Nat × Bool)) ->
    (Nat -> Option Bool) × List Nat
  | _, r, [] => (r, [])
  | D, r, (S, pi) :: I => match firstNF r D with
    | none => (r, [])
    | some i => match splitAt D i with
      | none => (r, [])
      | some (t, D2) =>
        ((dec D2 (updL (clr r (pick t S)) pi) I).1,
          pick t S ++ (dec D2 (updL (clr r (pick t S)) pi) I).2)

theorem dec_nil (D : DNF) (r : Nat -> Option Bool) : dec D r [] = (r, []) := rfl

/-- The tail of one step of dec, with the split of the DNF as an argument. -/
def fin2 (r : Nat -> Option Bool) (S : List Nat) (pi : List (Nat × Bool))
    (I : List (List Nat × List (Nat × Bool))) : Option (Term × DNF) -> (Nat -> Option Bool) × List Nat
  | none => (r, [])
  | some (t, D2) =>
    ((dec D2 (updL (clr r (pick t S)) pi) I).1,
      pick t S ++ (dec D2 (updL (clr r (pick t S)) pi) I).2)

/-- One step of dec, with the search result as an argument. -/
def fin1 (D : DNF) (r : Nat -> Option Bool) (S : List Nat) (pi : List (Nat × Bool))
    (I : List (List Nat × List (Nat × Bool))) : Option Nat -> (Nat -> Option Bool) × List Nat
  | none => (r, [])
  | some i => fin2 r S pi I (splitAt D i)

theorem dec_fin (D : DNF) (r : Nat -> Option Bool) (S : List Nat) (pi : List (Nat × Bool))
    (I : List (List Nat × List (Nat × Bool))) :
    dec D r ((S, pi) :: I) = fin1 D r S pi I (firstNF r D) := by
  show (match firstNF r D with
    | none => (r, [])
    | some i => match splitAt D i with
      | none => (r, [])
      | some (t, D2) =>
        ((dec D2 (updL (clr r (pick t S)) pi) I).1,
          pick t S ++ (dec D2 (updL (clr r (pick t S)) pi) I).2)) = fin1 D r S pi I (firstNF r D)
  cases firstNF r D with
  | none => rfl
  | some i =>
    show (match splitAt D i with
      | none => (r, [])
      | some (t, D2) =>
        ((dec D2 (updL (clr r (pick t S)) pi) I).1,
          pick t S ++ (dec D2 (updL (clr r (pick t S)) pi) I).2)) = fin2 r S pi I (splitAt D i)
    cases splitAt D i with
    | none => rfl
    | some p => rfl

/-- dec depends on the code only pointwise. -/
theorem dec_congr : forall (I : List (List Nat × List (Nat × Bool))) (D : DNF)
    (r r' : Nat -> Option Bool), (forall w, r w = r' w) ->
    (forall w, (dec D r I).1 w = (dec D r' I).1 w) /\ (dec D r I).2 = (dec D r' I).2
  | [], _, _, _, h => And.intro h rfl
  | (S, pi) :: I, D, r, r', h => by
    rw [dec_fin D r S pi I, dec_fin D r' S pi I, firstNF_congr r r' h D]
    cases firstNF r' D with
    | none => exact And.intro h rfl
    | some i =>
      show (forall w, (fin2 r S pi I (splitAt D i)).1 w = (fin2 r' S pi I (splitAt D i)).1 w) /\
        (fin2 r S pi I (splitAt D i)).2 = (fin2 r' S pi I (splitAt D i)).2
      cases splitAt D i with
      | none => exact And.intro h rfl
      | some p =>
        have ih := dec_congr I p.2 (updL (clr r (pick p.1 S)) pi) (updL (clr r' (pick p.1 S)) pi)
          (updL_congr pi _ _ (clr_congr r r' h (pick p.1 S)))
        refine And.intro ih.1 ?_
        show pick p.1 S ++ (dec p.2 (updL (clr r (pick p.1 S)) pi) I).2 =
          pick p.1 S ++ (dec p.2 (updL (clr r' (pick p.1 S)) pi) I).2
        rw [ih.2]

/-- One step of dec, when the search finds position |D1| of D1 ++ t :: D2. -/
theorem dec_cons (D1 D2 : DNF) (t : Term) (r : Nat -> Option Bool) (S : List Nat)
    (pi : List (Nat × Bool)) (I : List (List Nat × List (Nat × Bool)))
    (hf : firstNF r (D1 ++ t :: D2) = some D1.length) :
    dec (D1 ++ t :: D2) r ((S, pi) :: I) =
      ((dec D2 (updL (clr r (pick t S)) pi) I).1,
        pick t S ++ (dec D2 (updL (clr r (pick t S)) pi) I).2) := by
  rw [dec_fin, hf]
  show fin2 r S pi I (splitAt (D1 ++ t :: D2) D1.length) = _
  rw [splitAt_find t D2 D1]
  rfl

end Found.Pnp361

#print axioms Found.Pnp361.splitAt_find
#print axioms Found.Pnp361.updL_app
#print axioms Found.Pnp361.dec_nil
#print axioms Found.Pnp361.dec_fin
#print axioms Found.Pnp361.dec_cons
#print axioms Found.Pnp361.dec_congr
