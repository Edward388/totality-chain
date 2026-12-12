/-
  T330 piece 344. found/Pnp344 -- splitting a path of a query tree (route W, algorithmic side:
  seventh piece toward satisfiability of bounded-depth circuits; the long path of the canonical
  tree is cut into the blocks of the terms it queries, as in Razborov's encoding).

  updL rho p extends rho by all the answers of p, in order. A path of the query tree of the list l
  either stays inside the queries (all its variables are in l), or it is a prefix p1 of queried
  variables of l followed by a path of the continuation k applied to rho extended by p1 (qry_split).
    * updL;
    * qry_split.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp343

namespace Found.Pnp344

open Found.Pnp327 (upd)
open Found.Pnp339 (DT qry)
open Found.Pnp341 (Follows)
open Found.Pnp115 (mem_cons_cases)

/-- Extend rho by all the answers of p, in order. -/
def updL : (Nat -> Option Bool) -> List (Nat × Bool) -> (Nat -> Option Bool)
  | rho, [] => rho
  | rho, (v, b) :: p => updL (upd rho v b) p

/-- A path of a query tree stays among the queried variables, or splits into a queried prefix and
    a path of the continuation at the extended assignment. -/
theorem qry_split (k : (Nat -> Option Bool) -> DT) :
    forall (l : List Nat) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (T' : DT),
      Follows p (qry k l rho) T' ->
      (Exists fun p1 : List (Nat × Bool) => Exists fun p2 : List (Nat × Bool) =>
        p = p1 ++ p2 /\ (forall x, x ∈ p1 -> x.1 ∈ l) /\ Follows p2 (k (updL rho p1)) T') \/
      (forall x, x ∈ p -> x.1 ∈ l)
  | [], rho, p, T', hf =>
    Or.inl (Exists.intro [] (Exists.intro p (And.intro rfl (And.intro
      (fun (x : Nat × Bool) (hx : x ∈ ([] : List (Nat × Bool))) => nomatch hx) hf))))
  | v :: l, rho, p, T', hf => by
    have e : qry k (v :: l) rho = (match rho v with
        | some _ => qry k l rho
        | none => .node v (qry k l (upd rho v false)) (qry k l (upd rho v true))) := rfl
    rw [e] at hf
    cases hv : rho v with
    | some c =>
      rw [hv] at hf
      cases qry_split k l rho p T' hf with
      | inl h =>
        obtain ⟨p1, p2, ep, hm, hf2⟩ := h
        exact Or.inl ⟨p1, p2, ep, fun x hx => List.Mem.tail v (hm x hx), hf2⟩
      | inr h => exact Or.inr (fun x hx => List.Mem.tail v (h x hx))
    | none =>
      rw [hv] at hf
      cases p with
      | nil => exact Or.inr (fun (x : Nat × Bool) (hx : x ∈ ([] : List (Nat × Bool))) => nomatch hx)
      | cons y p =>
        obtain ⟨w, b⟩ := y
        obtain ⟨ew, hf'⟩ := hf
        have hb : Follows p (qry k l (upd rho v b)) T' := by
          cases b with
          | true => exact hf'
          | false => exact hf'
        cases qry_split k l (upd rho v b) p T' hb with
        | inl h =>
          obtain ⟨p1, p2, ep, hm, hf2⟩ := h
          refine Or.inl ⟨(w, b) :: p1, p2, by rw [ep]; rfl, fun x hx => ?_, ?_⟩
          · cases mem_cons_cases hx with
            | inl ex => rw [ex, ew]; exact List.Mem.head l
            | inr hx' => exact List.Mem.tail v (hm x hx')
          · show Follows p2 (k (updL (upd rho w b) p1)) T'
            rw [ew]; exact hf2
        | inr h =>
          refine Or.inr (fun x hx => ?_)
          cases mem_cons_cases hx with
          | inl ex => rw [ex, ew]; exact List.Mem.head l
          | inr hx' => exact List.Mem.tail v (h x hx')

end Found.Pnp344

#print axioms Found.Pnp344.updL
#print axioms Found.Pnp344.qry_split
