/-
  T330 piece 347. found/Pnp347 -- a completed query block assigns every queried variable
  (route W, algorithmic side: tenth piece toward satisfiability of bounded-depth circuits; in
  Razborov's encoding a full block fixes all free variables of its term, so the term is decided).

  Extending by a path keeps every variable already assigned (asg_updL). A path of the query tree of
  l that reaches the continuation does so after a prefix p1 at whose end every variable of l is
  assigned (qry_split_full): it strengthens Pnp344.qry_split by this completeness.
    * asg_updL, qry_split_full.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp346

namespace Found.Pnp347

open Found.Pnp327 (upd upd_same)
open Found.Pnp339 (DT qry Asg asg_upd)
open Found.Pnp341 (Follows)
open Found.Pnp344 (updL)
open Found.Pnp115 (mem_cons_cases)

theorem asg_updL : forall (p : List (Nat × Bool)) (rho : Nat -> Option Bool) (w : Nat),
    Asg rho w -> Asg (updL rho p) w
  | [], _, _, h => h
  | (v, b) :: p, rho, w, h => asg_updL p (upd rho v b) w (asg_upd rho v w b h)

/-- A path of a query tree that reaches the continuation passes a prefix p1 after which every
    queried variable is assigned. -/
theorem qry_split_full (k : (Nat -> Option Bool) -> DT) :
    forall (l : List Nat) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (T' : DT),
      Follows p (qry k l rho) T' ->
      (Exists fun p1 : List (Nat × Bool) => Exists fun p2 : List (Nat × Bool) =>
        p = p1 ++ p2 /\ (forall x, x ∈ p1 -> x.1 ∈ l) /\
        (forall v, v ∈ l -> Asg (updL rho p1) v) /\ Follows p2 (k (updL rho p1)) T') \/
      (forall x, x ∈ p -> x.1 ∈ l)
  | [], rho, p, T', hf =>
    Or.inl (Exists.intro [] (Exists.intro p (And.intro rfl (And.intro
      (fun (x : Nat × Bool) (hx : x ∈ ([] : List (Nat × Bool))) => nomatch hx)
      (And.intro (fun (v : Nat) (hv : v ∈ ([] : List Nat)) => nomatch hv) hf)))))
  | v :: l, rho, p, T', hf => by
    have e : qry k (v :: l) rho = (match rho v with
        | some _ => qry k l rho
        | none => .node v (qry k l (upd rho v false)) (qry k l (upd rho v true))) := rfl
    rw [e] at hf
    cases hv : rho v with
    | some c =>
      rw [hv] at hf
      cases qry_split_full k l rho p T' hf with
      | inl h =>
        obtain ⟨p1, p2, ep, hm, ha, hf2⟩ := h
        refine Or.inl (Exists.intro p1 (Exists.intro p2 (And.intro ep (And.intro
          (fun x hx => List.Mem.tail v (hm x hx)) (And.intro (fun w hw => ?_) hf2)))))
        cases mem_cons_cases hw with
        | inl ew => rw [ew]; exact asg_updL p1 rho v ⟨c, hv⟩
        | inr hw' => exact ha w hw'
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
        cases qry_split_full k l (upd rho v b) p T' hb with
        | inl h =>
          obtain ⟨p1, p2, ep, hm, ha, hf2⟩ := h
          rw [ew]
          refine Or.inl (Exists.intro ((v, b) :: p1) (Exists.intro p2 (And.intro (by rw [ep]; rfl)
            (And.intro (fun x hx => ?_) (And.intro (fun u hu => ?_) hf2)))))
          · cases mem_cons_cases hx with
            | inl ex => rw [ex]; exact List.Mem.head l
            | inr hx' => exact List.Mem.tail v (hm x hx')
          · cases mem_cons_cases hu with
            | inl eu => rw [eu]; exact asg_updL p1 (upd rho v b) v ⟨b, upd_same rho v b⟩
            | inr hu' => exact ha u hu'
        | inr h =>
          refine Or.inr (fun x hx => ?_)
          cases mem_cons_cases hx with
          | inl ex => rw [ex, ew]; exact List.Mem.head l
          | inr hx' => exact List.Mem.tail v (h x hx')

end Found.Pnp347

#print axioms Found.Pnp347.asg_updL
#print axioms Found.Pnp347.qry_split_full
