/-
  T330 piece 429. found/Pnp429 -- a path of the canonical tree that ends at a leaf has covering
  blocks (route W, algorithmic side: third counting piece of the extended switching lemma).

  In the canonical tree of a sequence of DNFs (Pnp426.seqT), the path through every DNF but the last
  reaches a leaf of that DNF's canonical tree. A query tree cannot end in a leaf before every
  variable of its list is assigned (qry_split_leaf), so on such a path every queried term is
  queried to the end: the block structure BlkC is Pnp356.BlkF without the alternative of a path
  that stops inside a term (ct_blocksC), and it implies BlkF (blkC_F).
    * BlkC;
    * qry_split_leaf, ct_blocksC, blkC_F.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp428

namespace Found.Pnp429

open Found.Pnp327 (upd upd_same)
open Found.Pnp329 (ext)
open Found.Pnp337 (DNF evalTerm)
open Found.Pnp339 (DT qry ct falsT vs Asg)
open Found.Pnp341 (Follows)
open Found.Pnp344 (updL)
open Found.Pnp345 (follows_leaf)
open Found.Pnp347 (asg_updL)
open Found.Pnp356 (BlkF)
open Found.Pnp115 (mem_cons_cases)

/-- A query tree path that ends at a leaf has queried all of its list. -/
theorem qry_split_leaf (k : (Nat -> Option Bool) -> DT) (c : Bool) :
    forall (l : List Nat) (rho : Nat -> Option Bool) (p : List (Nat × Bool)),
      Follows p (qry k l rho) (.leaf c) ->
      Exists fun p1 : List (Nat × Bool) => Exists fun p2 : List (Nat × Bool) =>
        p = p1 ++ p2 /\ (forall x, x ∈ p1 -> x.1 ∈ l) /\
        (forall v, v ∈ l -> Asg (updL rho p1) v) /\ Follows p2 (k (updL rho p1)) (.leaf c)
  | [], rho, p, hf =>
    Exists.intro [] (Exists.intro p (And.intro rfl (And.intro
      (fun (x : Nat × Bool) (hx : x ∈ ([] : List (Nat × Bool))) => nomatch hx)
      (And.intro (fun (v : Nat) (hv : v ∈ ([] : List Nat)) => nomatch hv) hf))))
  | v :: l, rho, p, hf => by
    have e : qry k (v :: l) rho = (match rho v with
        | some _ => qry k l rho
        | none => .node v (qry k l (upd rho v false)) (qry k l (upd rho v true))) := rfl
    rw [e] at hf
    cases hv : rho v with
    | some c' =>
      rw [hv] at hf
      obtain ⟨p1, p2, ep, hm, ha, hf2⟩ := qry_split_leaf k c l rho p hf
      refine Exists.intro p1 (Exists.intro p2 (And.intro ep (And.intro
        (fun x hx => List.Mem.tail v (hm x hx)) (And.intro (fun w hw => ?_) hf2))))
      cases mem_cons_cases hw with
      | inl ew => rw [ew]; exact asg_updL p1 rho v ⟨c', hv⟩
      | inr hw' => exact ha w hw'
    | none =>
      rw [hv] at hf
      cases p with
      | nil => cases hf
      | cons y p =>
        obtain ⟨w, b⟩ := y
        obtain ⟨ew, hf'⟩ := hf
        have hb : Follows p (qry k l (upd rho v b)) (.leaf c) := by
          cases b with
          | true => exact hf'
          | false => exact hf'
        obtain ⟨p1, p2, ep, hm, ha, hf2⟩ := qry_split_leaf k c l (upd rho v b) p hb
        rw [ew]
        refine Exists.intro ((v, b) :: p1) (Exists.intro p2 (And.intro (by rw [ep]; rfl)
          (And.intro (fun x hx => ?_) (And.intro (fun u hu => ?_) hf2))))
        · cases mem_cons_cases hx with
          | inl ex => rw [ex]; exact List.Mem.head l
          | inr hx' => exact List.Mem.tail v (hm x hx')
        · cases mem_cons_cases hu with
          | inl eu => rw [eu]; exact asg_updL p1 (upd rho v b) v ⟨b, upd_same rho v b⟩
          | inr hu' => exact ha u hu'

/-- The block structure of a path that ends at a leaf: every queried term is queried to the end. -/
def BlkC : DNF -> (Nat -> Option Bool) -> List (Nat × Bool) -> Prop
  | [], _, p => p = []
  | t :: D, rho, p =>
    (falsT rho t = true /\ BlkC D rho p) \/
    (falsT rho t = false /\
      Exists fun p1 : List (Nat × Bool) => Exists fun p2 : List (Nat × Bool) =>
        p = p1 ++ p2 /\ (forall x, x ∈ p1 -> x.1 ∈ vs t) /\
        (forall v, v ∈ vs t -> Asg (updL rho p1) v) /\
        (p2 = [] \/ (evalTerm (ext (updL rho p1)) t = false /\ BlkC D (updL rho p1) p2)))

theorem ct_blocksC (c : Bool) : forall (D : DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)),
    Follows p (ct D rho) (.leaf c) -> BlkC D rho p
  | [], _, p, hf => follows_leaf false p (.leaf c) hf
  | t :: D, rho, p, hf => by
    have e : ct (t :: D) rho = (match falsT rho t with
        | true => ct D rho
        | false => qry (fun r => match evalTerm (ext r) t with
            | true => .leaf true
            | false => ct D r) (vs t) rho) := rfl
    rw [e] at hf
    cases hft : falsT rho t with
    | true =>
      rw [hft] at hf
      exact Or.inl (And.intro hft (ct_blocksC c D rho p hf))
    | false =>
      rw [hft] at hf
      refine Or.inr (And.intro hft ?_)
      obtain ⟨p1, p2, ep, hm, ha, hf2⟩ := qry_split_leaf _ c (vs t) rho p hf
      refine Exists.intro p1 (Exists.intro p2 (And.intro ep (And.intro hm (And.intro ha ?_))))
      revert hf2
      cases hv : evalTerm (ext (updL rho p1)) t with
      | true =>
        intro hf2
        exact Or.inl (follows_leaf true p2 (.leaf c) hf2)
      | false =>
        intro hf2
        exact Or.inr (And.intro (by first | exact hv | rfl) (ct_blocksC c D (updL rho p1) p2 hf2))

theorem blkC_F : forall (D : DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)), BlkC D rho p -> BlkF D rho p
  | [], _, _, h => h
  | _ :: D, rho, p, h => by
    cases h with
    | inl h1 => exact Or.inl (And.intro h1.1 (blkC_F D rho p h1.2))
    | inr h2 =>
      obtain ⟨hf, p1, p2, ep, hm, ha, hr⟩ := h2
      refine Or.inr (And.intro hf (Or.inr (Exists.intro p1 (Exists.intro p2
        (And.intro ep (And.intro hm (And.intro ha ?_)))))))
      cases hr with
      | inl h0 => exact Or.inl h0
      | inr h3 => exact Or.inr (And.intro h3.1 (blkC_F D (updL rho p1) p2 h3.2))

end Found.Pnp429

#print axioms Found.Pnp429.qry_split_leaf
#print axioms Found.Pnp429.ct_blocksC
#print axioms Found.Pnp429.blkC_F
