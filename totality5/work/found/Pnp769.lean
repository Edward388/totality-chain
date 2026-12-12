/-
  T330 piece 769. found/Pnp769 -- the truth table of a language and the circuits computing it
  (route (a)-3: linking P/poly (Pnp679.InPpoly) to circuit truth tables (Pnp760.tabC), the step a
  Kannan-type lower bound and the easy-witness method use).

  tabL n L lists L on all inputs of length n. A circuit computing L on all inputs of length n at
  wire o has truth table tabL n L (tab_of_circ). So a language in P/poly has, for every n, a
  circuit of size pe e n whose table is its table (ppoly_tab), and a language whose table at n is
  one of the tables missed by Pnp766.circ_shannon_sz is computed by no circuit of the counted kind
  at n (hard_at).
    * tabL; map_congr_in, tab_of_circ, ppoly_tab, hard_at.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp766

namespace Found.Pnp769

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp679 (Circ rdW evalC sizeC InPpoly)
open Found.Pnp191 (asg)
open Found.Pnp760 (tabC)
open Found.Pnp766 (GatesB)

/-- The truth table of L on inputs of length n. -/
def tabL (n : Nat) (L : List Bool -> Bool) : List Bool := (allBits n).map L

theorem map_congr_in (f g : List Bool -> Bool) : forall A : List (List Bool),
    (forall p, InL p A -> f p = g p) -> A.map f = A.map g
  | [], _ => rfl
  | a :: A, h => by
    show f a :: A.map f = g a :: A.map g
    rw [h a (Or.inl rfl), map_congr_in f g A (fun p hp => h p (Or.inr hp))]

theorem tab_of_circ (n : Nat) (L : List Bool -> Bool) (C : Circ) (o : Nat)
    (h : forall x : List Bool, x.length = n -> rdW (evalC (asg x) C) o = L x) : tabC n C o = tabL n L :=
  map_congr_in _ _ (allBits n) (fun p hp => h p (allBits_len n p hp))

theorem ppoly_tab (L : List Bool -> Bool) (h : InPpoly L) :
    Exists fun e : PE => forall n, Exists fun C : Circ => Exists fun o : Nat =>
      sizeC C <= pe e n /\ tabC n C o = tabL n L :=
  match h with
  | ⟨e, he⟩ => ⟨e, fun n => match he n with
    | ⟨C, o, hs, hc⟩ => ⟨C, o, hs, tab_of_circ n L C o hc⟩⟩

/-- A language whose table at n is a missed table is computed by no circuit of the counted kind. -/
theorem hard_at (n q W s o : Nat) (p : List Bool)
    (hp : forall C : Circ, C.length = s -> GatesB q W C -> Not (tabC n C o = p))
    (L : List Bool -> Bool) (hL : tabL n L = p) (C : Circ) (hs : C.length = s) (hg : GatesB q W C) :
    Not (forall x : List Bool, x.length = n -> rdW (evalC (asg x) C) o = L x) :=
  fun hc => hp C hs hg ((tab_of_circ n L C o hc).trans hL)

end Found.Pnp769

#print axioms Found.Pnp769.map_congr_in
#print axioms Found.Pnp769.tab_of_circ
#print axioms Found.Pnp769.ppoly_tab
#print axioms Found.Pnp769.hard_at
