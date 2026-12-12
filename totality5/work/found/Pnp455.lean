/-
  T330 piece 455. found/Pnp455 -- the switched leaves on a region of the switching algorithm
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3, the output of the
  algorithm on one region).

  walk T p reads the answers of p down the tree T and returns the label of the leaf reached, the
  part of p used and the rest; for a full path q of T, walk T (q ++ r) = (c, q, r) with q leading
  to a c-leaf (walk_full). regOut k Ds rho p mask turns the DNFs of Ds, along the region (p, mask),
  into layered-circuit leaves: an untargeted DNF D becomes the CNF negD (shortT false k (ct D rho))
  of width at most k (its clauses are negated short 0-paths), a targeted one becomes the constant CNF with the
  label of the leaf of its path, and the restriction is extended by that path for the next DNF. On
  every assignment consistent with rho that lies in the region, each output leaf has the value of
  its DNF (reg_out); every CNF leaf has clauses of width at most k (out_width).
    * walk, cstL, regOut;
    * walk_full, ev_cstL, ev_untarget, reg_out, out_width.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp454
import found.Pnp329
import found.Pnp337
import found.Pnp339
import found.Pnp341
import found.Pnp344
import found.Pnp362
import found.Pnp369
import found.Pnp373
import found.Pnp383
import found.Pnp444
import found.Pnp446
import found.Pnp451

namespace Found.Pnp455

open Found.RootComp (CNF evalCNF)
open Found.Pnp329 (Cons)
open Found.Pnp337 (DNF evalDNF negD negT cnf_negD not_not')
open Found.Pnp339 (DT evalDT ct ct_eval)
open Found.Pnp341 (Follows Agrees)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp373 (mem_filtB)
open Found.Pnp383 (LC evC)
open Found.Pnp444 (shortT short_evalC short_len)
open Found.Pnp446 (fullP)
open Found.Pnp451 (InReg cons_updL eval_tg)

/-- Read the answers of p down T: the leaf label, the part used, the rest. -/
def walk : DT -> List (Nat × Bool) -> Bool × List (Nat × Bool) × List (Nat × Bool)
  | .leaf c, p => (c, [], p)
  | .node _ _ _, [] => (false, [], [])
  | .node _ _ r, (w, true) :: p => ((walk r p).1, (w, true) :: (walk r p).2.1, (walk r p).2.2)
  | .node _ l _, (w, false) :: p => ((walk l p).1, (w, false) :: (walk l p).2.1, (walk l p).2.2)

theorem walk_full : forall (T : DT) (q r : List (Nat × Bool)), q ∈ fullP T ->
    (walk T (q ++ r)).2.1 = q /\ (walk T (q ++ r)).2.2 = r /\ Follows q T (.leaf (walk T (q ++ r)).1)
  | .leaf c, q, r, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e =>
      rw [e]
      exact ⟨rfl, rfl, rfl⟩
    | inr h' => exact nomatch h'
  | .node v l r0, q, r, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨q', hq', e⟩ := mem_map_inv _ _ q h1
      rw [e]
      obtain ⟨i1, i2, i3⟩ := walk_full l q' r hq'
      refine ⟨?_, i2, rfl, i3⟩
      show (v, false) :: (walk l (q' ++ r)).2.1 = (v, false) :: q'
      rw [i1]
    | inr h2 =>
      obtain ⟨q', hq', e⟩ := mem_map_inv _ _ q h2
      rw [e]
      obtain ⟨i1, i2, i3⟩ := walk_full r0 q' r hq'
      refine ⟨?_, i2, rfl, i3⟩
      show (v, true) :: (walk r0 (q' ++ r)).2.1 = (v, true) :: q'
      rw [i1]

/-- The constant leaf, as a CNF. -/
def cstL : Bool -> LC
  | true => .cnf []
  | false => .cnf [[]]

theorem ev_cstL (a : Nat -> Bool) : forall c : Bool, evC a (cstL c) = c
  | true => rfl
  | false => rfl

/-- The leaves produced on the region (p, mask). -/
def regOut (k : Nat) : List DNF -> (Nat -> Option Bool) -> List (Nat × Bool) -> List Bool -> List LC
  | [], _, _, _ => []
  | _ :: _, _, _, [] => []
  | D :: Ds, rho, p, false :: m => .cnf (negD (shortT false k (ct D rho))) :: regOut k Ds rho p m
  | D :: Ds, rho, p, true :: m =>
    cstL (walk (ct D rho) p).1 :: regOut k Ds (updL rho (walk (ct D rho) p).2.1) (walk (ct D rho) p).2.2 m

theorem ev_untarget (a : Nat -> Bool) (k : Nat) (D : DNF) (rho : Nat -> Option Bool) (hc : Cons a rho)
    (h : evalDNF a (Found.Pnp444.longT k (ct D rho)) = false) :
    evC a (.cnf (negD (shortT false k (ct D rho)))) = evalDNF a D := by
  show evalCNF a (negD (shortT false k (ct D rho))) = evalDNF a D
  rw [cnf_negD, short_evalC a false k (ct D rho) h, ← ct_eval a D rho hc]
  cases evalDT a (ct D rho) with
  | true => rfl
  | false => rfl

/-- On the region, every output leaf has the value of its DNF. -/
theorem reg_out (k : Nat) (a : Nat -> Bool) : forall (Ds : List DNF) (rho : Nat -> Option Bool)
    (pm : List (Nat × Bool) × List Bool), Cons a rho -> InReg k a Ds rho pm ->
    (regOut k Ds rho pm.1 pm.2).map (evC a) = Ds.map (evalDNF a)
  | [], _, _, _, _ => rfl
  | D :: Ds, rho, pm, hc, h => by
    cases h with
    | inl u =>
      obtain ⟨pm', e, hl, hr⟩ := u
      rw [e]
      show evC a (.cnf (negD (shortT false k (ct D rho)))) :: (regOut k Ds rho pm'.1 pm'.2).map (evC a) =
        evalDNF a D :: Ds.map (evalDNF a)
      rw [ev_untarget a k D rho hc hl, reg_out k a Ds rho pm' hc hr]
    | inr t =>
      obtain ⟨q, pm', hq, ha, e, hr⟩ := t
      rw [e]
      have hw := walk_full (ct D rho) q pm'.1 (mem_filtB _ _ q hq).1
      show evC a (cstL (walk (ct D rho) (q ++ pm'.1)).1) ::
          (regOut k Ds (updL rho (walk (ct D rho) (q ++ pm'.1)).2.1) (walk (ct D rho) (q ++ pm'.1)).2.2 pm'.2).map (evC a) =
        evalDNF a D :: Ds.map (evalDNF a)
      rw [hw.1, hw.2.1, ev_cstL, eval_tg a D rho hc q _ hw.2.2 ha,
        reg_out k a Ds (updL rho q) pm' (cons_updL a q rho hc ha) hr]

/-- Every CNF output leaf has clauses of width at most k. -/
theorem out_width (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool))
    (m : List Bool) (C : CNF), LC.cnf C ∈ regOut k Ds rho p m -> forall c, c ∈ C -> c.length <= k
  | [], _, _, _, _, h => nomatch h
  | _ :: _, _, _, [], _, h => nomatch h
  | D :: Ds, rho, p, false :: m, C, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e =>
      intro c hc
      cases e
      obtain ⟨t, ht, et⟩ := mem_map_inv negT _ c hc
      rw [et]
      exact Nat.le_trans (Nat.le_of_eq (Found.Pnp337.len_negT t)) (short_len false k (ct D rho) t ht)
    | inr h' => exact out_width k Ds rho p m C h'
  | D :: Ds, rho, p, true :: m, C, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e =>
      intro c hc
      cases e1 : (walk (ct D rho) p).1 with
      | true =>
        rw [e1] at e
        cases e
        exact nomatch hc
      | false =>
        rw [e1] at e
        cases e
        cases Found.Pnp115.mem_cons_cases hc with
        | inl ec => rw [ec]; exact Nat.zero_le k
        | inr hc' => exact nomatch hc'
    | inr h' => exact out_width k Ds _ _ m C h'

end Found.Pnp455

#print axioms Found.Pnp455.walk_full
#print axioms Found.Pnp455.ev_cstL
#print axioms Found.Pnp455.ev_untarget
#print axioms Found.Pnp455.reg_out
#print axioms Found.Pnp455.out_width
