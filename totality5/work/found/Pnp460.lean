/-
  T330 piece 460. found/Pnp460 -- the negation of a layered circuit (route W, algorithmic side:
  the depth reduction of Impagliazzo, Matthews and Paturi 2012, Lemma 3.4, at levels whose leaves
  are CNFs).

  negC swaps OR and AND gates and turns a DNF leaf D into the CNF leaf negD D and a CNF leaf C into
  the DNF leaf negD C. Its value is the negation (ev_neg, De Morgan), it maps Lay t b to
  Lay t (!b) (lay_neg), keeps the width of the leaves (wd_neg), and turns a circuit with CNF leaves
  only into one with DNF leaves only (alld_neg). So the one-level step of Pnp459, stated for DNF
  leaves, also applies at levels with CNF leaves, through negC.
    * negC, negCL, AllC, AllCL;
    * ev_neg, evO_neg, evA_neg, mem_negCL, lay_neg, len_negD_mem, wd_neg, wdL_neg, alld_neg, alldL_neg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp459
import found.Pnp337
import found.Pnp369
import found.Pnp378
import found.Pnp383
import found.Pnp384
import found.Pnp456

namespace Found.Pnp460

open Found.RootComp (CNF evalCNF)
open Found.Pnp337 (DNF evalDNF negD negT cnf_negD len_negT)
open Found.Pnp378 (eval_negC)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC evC evCO evCA)
open Found.Pnp384 (Lay)
open Found.Pnp456 (AllD AllDL)
open Found.Pnp459 (Wd WdL wdL_mem)

mutual
def negC : LC -> LC
  | .dnf D => .cnf (negD D)
  | .cnf C => .dnf (negD C)
  | .orL l => .andL (negCL l)
  | .andL l => .orL (negCL l)
def negCL : List LC -> List LC
  | [] => []
  | f :: l => negC f :: negCL l
end

mutual
def AllC : LC -> Prop
  | .dnf _ => False
  | .cnf _ => True
  | .orL l => AllCL l
  | .andL l => AllCL l
def AllCL : List LC -> Prop
  | [] => True
  | f :: l => AllC f /\ AllCL l
end

mutual
theorem ev_neg (a : Nat -> Bool) : forall f : LC, evC a (negC f) = !evC a f
  | .dnf D => cnf_negD a D
  | .cnf C => eval_negC a C
  | .orL l => evA_neg a l
  | .andL l => evO_neg a l
theorem evA_neg (a : Nat -> Bool) : forall l : List LC, evCA a (negCL l) = !evCO a l
  | [] => rfl
  | f :: l => by
    show (evC a (negC f) && evCA a (negCL l)) = !(evC a f || evCO a l)
    rw [ev_neg a f, evA_neg a l]
    cases evC a f with
    | true => rfl
    | false => rfl
theorem evO_neg (a : Nat -> Bool) : forall l : List LC, evCO a (negCL l) = !evCA a l
  | [] => rfl
  | f :: l => by
    show (evC a (negC f) || evCO a (negCL l)) = !(evC a f && evCA a l)
    rw [ev_neg a f, evO_neg a l]
    cases evC a f with
    | true => rfl
    | false => rfl
end

theorem mem_negCL : forall (l : List LC) (x : LC), x ∈ negCL l -> Exists fun y => y ∈ l /\ x = negC y
  | [], _, h => nomatch h
  | y :: l, x, h => by
    cases h with
    | head => exact ⟨y, List.Mem.head l, rfl⟩
    | tail _ h' =>
      obtain ⟨z, hz, e⟩ := mem_negCL l x h'
      exact ⟨z, List.Mem.tail y hz, e⟩

theorem lay_neg : forall (t : Nat) (b : Bool) (f : LC), Lay t b f -> Lay t (!b) (negC f)
  | 0, true, f, h => by
    obtain ⟨D, e⟩ := h
    subst e
    exact ⟨negD D, rfl⟩
  | 0, false, f, h => by
    obtain ⟨C, e⟩ := h
    subst e
    exact ⟨negD C, rfl⟩
  | t + 1, true, f, h => by
    obtain ⟨g, l, e, hl⟩ := h
    subst e
    refine ⟨negC g, negCL l, rfl, fun x hx => ?_⟩
    obtain ⟨y, hy, ex⟩ := mem_negCL (g :: l) x hx
    rw [ex]
    exact lay_neg t false y (hl y hy)
  | t + 1, false, f, h => by
    obtain ⟨g, l, e, hl⟩ := h
    subst e
    refine ⟨negC g, negCL l, rfl, fun x hx => ?_⟩
    obtain ⟨y, hy, ex⟩ := mem_negCL (g :: l) x hx
    rw [ex]
    exact lay_neg t true y (hl y hy)

theorem len_negD_mem (k : Nat) (D : DNF) (h : forall t, t ∈ D -> t.length <= k) :
    forall c, c ∈ negD D -> c.length <= k := fun c hc => by
  obtain ⟨t, ht, e⟩ := mem_map_inv negT D c hc
  rw [e, len_negT]
  exact h t ht

mutual
theorem wd_neg (k : Nat) : forall f : LC, Wd k f -> Wd k (negC f)
  | .dnf D, h => len_negD_mem k D h
  | .cnf C, h => len_negD_mem k C h
  | .orL l, h => wdL_neg k l h
  | .andL l, h => wdL_neg k l h
theorem wdL_neg (k : Nat) : forall l : List LC, WdL k l -> WdL k (negCL l)
  | [], _ => True.intro
  | f :: l, h => And.intro (wd_neg k f h.1) (wdL_neg k l h.2)
end

mutual
theorem alld_neg : forall f : LC, AllC f -> AllD (negC f)
  | .dnf _, h => False.elim h
  | .cnf _, _ => True.intro
  | .orL l, h => alldL_neg l h
  | .andL l, h => alldL_neg l h
theorem alldL_neg : forall l : List LC, AllCL l -> AllDL (negCL l)
  | [], _ => True.intro
  | f :: l, h => And.intro (alld_neg f h.1) (alldL_neg l h.2)
end

end Found.Pnp460

#print axioms Found.Pnp460.ev_neg
#print axioms Found.Pnp460.evA_neg
#print axioms Found.Pnp460.evO_neg
#print axioms Found.Pnp460.mem_negCL
#print axioms Found.Pnp460.lay_neg
#print axioms Found.Pnp460.len_negD_mem
#print axioms Found.Pnp460.wd_neg
#print axioms Found.Pnp460.wdL_neg
#print axioms Found.Pnp460.alld_neg
#print axioms Found.Pnp460.alldL_neg
