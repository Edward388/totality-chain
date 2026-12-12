/-
  T330 piece 556. found/Pnp556 -- the next-level circuit on a leaf of the adaptive tree (route W,
  algorithmic side: the depth reduction of Impagliazzo, Matthews and Paturi on partial cubes, with
  no side constraints).

  swT T is the CNF of the negated 0-paths of a tree T (Pnp375.cnf_of_dt). On a leaf sigma of the
  adaptive tree with witness list Ts (Pnp555.Fit for the leaf DNFs of f), the circuit
  nxK f Ts replaces the DNF leaves of f in order by the CNFs swT T. It has the value of f on the
  region of sigma (nxK_ev), its new leaves have width at most k (swT_width), and it is a leaf switch
  of f (nxK_rep), so a layered circuit of depth t + 1 gives one of depth t after collapse (nxK_lay,
  by Pnp458.lay_rep).
    * swT, nxK;
    * swT_ev, swT_width, fit_vals, fit_shape, swT_cnf, nxK_ev, nxK_rep, nxK_lay.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp555
import found.Pnp458

namespace Found.Pnp556

open Found.RootComp (CNF evalCNF)
open Found.Pnp329 (Cons)
open Found.Pnp337 (DNF evalDNF negT negD len_negT)
open Found.Pnp339 (DT evalDT)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp375 (pathsT paths_width cnf_of_dt)
open Found.Pnp383 (LC evC col)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp456 (AllD subL sub_ev)
open Found.Pnp458 (Rep rep_subL lay_rep)
open Found.Pnp554 (ht_eq)
open Found.Pnp555 (Fit)

/-- The CNF of a tree: its negated 0-paths. -/
def swT (T : DT) : LC := .cnf (negD (pathsT false T))

/-- The next-level circuit: the DNF leaves of f replaced in order by the CNFs of the witnesses. -/
def nxK (f : LC) (Ts : List DT) : LC := (subL f (Ts.map swT ++ [])).1

theorem swT_ev (a : Nat -> Bool) (T : DT) : evC a (swT T) = evalDT a T := cnf_of_dt a T

theorem swT_width (k : Nat) (T : DT) (hT : Found.Pnp422.ht T <= k) :
    forall c, c ∈ negD (pathsT false T) -> c.length <= k := fun c hc => by
  obtain ⟨t, ht', e⟩ := mem_map_inv negT _ c hc
  rw [e, len_negT]
  refine Nat.le_trans (paths_width false T t ht') ?_
  rw [ht_eq]
  exact hT

theorem fit_vals (k : Nat) (sigma : Nat -> Option Bool) (a : Nat -> Bool) (hc : Cons a sigma) :
    forall (Ds : List DNF) (Ts : List DT), Fit k Ds Ts sigma -> (Ts.map swT).map (evC a) = Ds.map (evalDNF a)
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | D :: Ds, T :: Ts, h => by
    show evC a (swT T) :: (Ts.map swT).map (evC a) = evalDNF a D :: Ds.map (evalDNF a)
    rw [swT_ev, (h.2.1 a hc).symm, fit_vals k sigma a hc Ds Ts h.2.2]

theorem fit_shape (k : Nat) (sigma : Nat -> Option Bool) :
    forall (Ds : List DNF) (Ts : List DT), Fit k Ds Ts sigma ->
      (Ts.map swT).map (fun _ => ()) = Ds.map (fun _ => ())
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: Ds, _ :: Ts, h => congrArg (List.cons ()) (fit_shape k sigma Ds Ts h.2.2)

theorem swT_cnf (Ts : List DT) : forall o, o ∈ Ts.map swT -> Exists fun C : CNF => o = .cnf C := by
  intro o ho
  obtain ⟨T, _, e⟩ := mem_map_inv swT Ts o ho
  exact ⟨negD (pathsT false T), e⟩

/-- On the region of sigma the next-level circuit has the value of f. -/
theorem nxK_ev (k : Nat) (f : LC) (hd : AllD f) (Ts : List DT) (sigma : Nat -> Option Bool)
    (hf : Fit k (lvD f) Ts sigma) (a : Nat -> Bool) (hc : Cons a sigma) : evC a (nxK f Ts) = evC a f :=
  (sub_ev a f (Ts.map swT) [] hd (fit_vals k sigma a hc (lvD f) Ts hf)).1

theorem nxK_rep (k : Nat) (f : LC) (hd : AllD f) (Ts : List DT) (sigma : Nat -> Option Bool)
    (hf : Fit k (lvD f) Ts sigma) : Rep f (nxK f Ts) :=
  (rep_subL f (Ts.map swT) [] hd (fit_shape k sigma (lvD f) Ts hf) (swT_cnf Ts)).1

/-- One level less after collapse. -/
theorem nxK_lay (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (hd : AllD f) (Ts : List DT)
    (sigma : Nat -> Option Bool) (hf : Fit k (lvD f) Ts sigma) : Lay t b (col (nxK f Ts)) :=
  lay_rep t b f (nxK f Ts) hl (nxK_rep k f hd Ts sigma hf)

end Found.Pnp556

#print axioms Found.Pnp556.swT_ev
#print axioms Found.Pnp556.swT_width
#print axioms Found.Pnp556.fit_vals
#print axioms Found.Pnp556.fit_shape
#print axioms Found.Pnp556.swT_cnf
#print axioms Found.Pnp556.nxK_ev
#print axioms Found.Pnp556.nxK_rep
#print axioms Found.Pnp556.nxK_lay
