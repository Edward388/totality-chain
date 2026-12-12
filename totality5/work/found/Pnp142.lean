/-
  T330 piece 142. found/Pnp142 -- the branches of the canonical tree (proof complexity ladder,
  step 3: bounded-depth Frege).

  For the canonical tree ct G p of a matching DNF G:
    * ct_true: a branch with leaf true, together with p, contains some term of G;
    * ct_false: a branch with leaf false, together with p, contradicts every term of G
      (each term has a pair inconsistent with some pair of the branch or of p);
    * ct_E3, ct_E4: at the root, every true branch contains a term and every false branch is
      incompatible with every term.
  The query part qv ends on a path p' in which every vertex of the term is matched, so a term
  not contained in p' has a pair inconsistent with p' (end_inc). Bool tests are read back by
  memP_mem, subB_mem, subB_false, consPB_false, consB_false.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp141

namespace Found.Pnp142

open Found.Pnp115 (anyL mem_cons_cases beq_eq)
open Found.Pnp116 (anyL_ex)
open Found.Pnp122 (anyL_false_all)
open Found.Pnp133 (Cons Compat cons_symm ne_of_beq_false)
open Found.Pnp136 (MT brs mem_brsP mem_brsH)
open Found.Pnp139 (bsel usedP usedH)
open Found.Pnp141 (allP eqP memP subB consPB consB qv ct vtx mkCh mkCh_inch frH frP)

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem allP_mem {α : Type} (g : α -> Bool) : forall l : List α, allP g l = true -> forall a, a ∈ l -> g a = true
  | [], _, _, h => nomatch h
  | b :: l, h, a, ha => by
    have h' : (g b && allP g l) = true := h
    cases mem_cons_cases ha with
    | inl e => rw [e]; exact and_l h'
    | inr h2 => exact allP_mem g l (and_r h') a h2

theorem allP_false {α : Type} (g : α -> Bool) : forall l : List α, allP g l = false -> Exists fun a => a ∈ l /\ g a = false
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    have h' : (g b && allP g l) = false := h
    cases e : g b with
    | false => exact Exists.intro b (And.intro (List.Mem.head l) e)
    | true =>
      rw [e] at h'
      cases allP_false g l h' with
      | intro a ha => exact Exists.intro a (And.intro (List.Mem.tail b ha.1) ha.2)

theorem eqP_eq (a b : Nat × Nat) (h : eqP a b = true) : a = b := by
  have h1 : a.1 = b.1 := beq_eq _ _ (and_l h)
  have h2 : a.2 = b.2 := beq_eq _ _ (and_r h)
  show (a.1, a.2) = (b.1, b.2)
  rw [h1, h2]

theorem memP_mem (a : Nat × Nat) (p : List (Nat × Nat)) (h : memP a p = true) : a ∈ p := by
  cases anyL_ex _ p h with
  | intro b hb => rw [eqP_eq a b hb.2]; exact hb.1

theorem memP_false (a : Nat × Nat) (p : List (Nat × Nat)) (h : memP a p = false) : Not (a ∈ p) := fun m => by
  have t := anyL_false_all (eqP a) p h a m
  have t' : (Nat.beq a.1 a.1 && Nat.beq a.2 a.2) = false := t
  rw [Found.Pnp115.beq_self, Found.Pnp115.beq_self] at t'
  exact Bool.noConfusion t'

theorem subB_mem (tau p : List (Nat × Nat)) (h : subB tau p = true) : forall a, a ∈ tau -> a ∈ p :=
  fun a ha => memP_mem a p (allP_mem _ tau h a ha)

theorem subB_false (tau p : List (Nat × Nat)) (h : subB tau p = false) : Exists fun a => a ∈ tau /\ Not (a ∈ p) := by
  cases allP_false _ tau h with
  | intro a ha => exact Exists.intro a (And.intro ha.1 (memP_false a p ha.2))

theorem consPB_false (a b : Nat × Nat) (h : consPB a b = false) : Not (Cons a b) := fun c => by
  have h' : (match Nat.beq a.1 b.1, Nat.beq a.2 b.2 with
    | true, true => true | false, false => true | true, false => false | false, true => false) = false := h
  cases e1 : Nat.beq a.1 b.1 with
  | true =>
    cases e2 : Nat.beq a.2 b.2 with
    | true => rw [e1, e2] at h'; exact Bool.noConfusion h'
    | false => exact ne_of_beq_false _ _ e2 (c.1 (beq_eq _ _ e1))
  | false =>
    cases e2 : Nat.beq a.2 b.2 with
    | true => exact ne_of_beq_false _ _ e1 (c.2 (beq_eq _ _ e2))
    | false => rw [e1, e2] at h'; exact Bool.noConfusion h'

theorem consB_false (p tau : List (Nat × Nat)) (h : consB p tau = false) :
    Exists fun a => a ∈ tau /\ Exists fun b => b ∈ p /\ Not (Cons a b) := by
  cases allP_false _ tau h with
  | intro a ha =>
    cases allP_false _ p ha.2 with
    | intro b hb => exact Exists.intro a (And.intro ha.1 (Exists.intro b (And.intro hb.1 (consPB_false a b hb.2))))

/-- A vertex is matched in a path. -/
def Mat (v : Bool × Nat) (p : List (Nat × Nat)) : Prop :=
  (v.1 = true -> Exists fun b => b ∈ p /\ b.1 = v.2) /\ (v.1 = false -> Exists fun b => b ∈ p /\ b.2 = v.2)

def Inc (tau p : List (Nat × Nat)) : Prop := Exists fun a => a ∈ tau /\ Exists fun b => b ∈ p /\ Not (Cons a b)

theorem mat_cons (v : Bool × Nat) (p : List (Nat × Nat)) (c : Nat × Nat) (h : Mat v p) : Mat v (c :: p) :=
  And.intro (fun e => by cases h.1 e with | intro b hb => exact Exists.intro b (And.intro (List.Mem.tail c hb.1) hb.2))
    (fun e => by cases h.2 e with | intro b hb => exact Exists.intro b (And.intro (List.Mem.tail c hb.1) hb.2))

theorem end_inc (tau p : List (Nat × Nat)) (hm : forall v, v ∈ vtx tau -> Mat v p) (hs : subB tau p = false) : Inc tau p := by
  cases subB_false tau p hs with
  | intro a ha =>
    have va : (true, a.1) ∈ vtx tau :=
      Found.Pnp119.mem_cm_of _ (true, a.1) a (List.Mem.head _) tau ha.1
    cases (hm _ va).1 rfl with
    | intro b hb =>
      refine Exists.intro a (And.intro ha.1 (Exists.intro b (And.intro hb.1 (fun c => ?_))))
      have e2 : a.2 = b.2 := c.1 hb.2.symm
      have eab : a = b := by
        show (a.1, a.2) = (b.1, b.2)
        rw [hb.2, e2]
      exact ha.2 (eab ▸ hb.1)

/-- The branches of the query part of a term. -/
theorem qv_br (Pg Hl : List Nat) (k : List (Nat × Nat) -> MT) (tau : List (Nat × Nat)) :
    forall (vs : List (Bool × Nat)) (p : List (Nat × Nat)), (forall v, v ∈ vtx tau -> v ∈ vs \/ Mat v p) ->
    forall x, x ∈ brs (qv Pg Hl k tau vs p) ->
    (x.2 = true /\ forall a, a ∈ tau -> a ∈ x.1 \/ a ∈ p) \/
    (Exists fun p' => Exists fun y => y ∈ brs (k p') /\ y.2 = x.2 /\ (forall a, a ∈ y.1 -> a ∈ x.1) /\
      (forall a, a ∈ p' -> a ∈ x.1 \/ a ∈ p) /\ Inc tau p')
  | [], p, hv, x, hx => by
    have hx' : x ∈ brs (bsel (subB tau p) (.leaf true) (k p)) := hx
    cases e : subB tau p with
    | true =>
      rw [e] at hx'
      cases mem_cons_cases hx' with
      | inr h2 => exact nomatch h2
      | inl ex =>
        rw [ex]
        exact Or.inl (And.intro rfl (fun a ha => Or.inr (subB_mem tau p e a ha)))
    | false =>
      rw [e] at hx'
      have hm : forall v, v ∈ vtx tau -> Mat v p := fun v hv' => by
        cases hv v hv' with
        | inl h1 => exact nomatch h1
        | inr h2 => exact h2
      exact Or.inr (Exists.intro p (Exists.intro x (And.intro hx' (And.intro rfl (And.intro (fun a ha => ha)
        (And.intro (fun a ha => Or.inr ha) (end_inc tau p hm e)))))))
  | (true, i) :: vs, p, hv, x, hx => by
    have hx' : x ∈ brs (bsel (usedP p i) (qv Pg Hl k tau vs p)
      (.qp i (mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) (frH Hl p)))) := hx
    cases e : usedP p i with
    | true =>
      rw [e] at hx'
      refine qv_br Pg Hl k tau vs p (fun v hv' => ?_) x hx'
      cases hv v hv' with
      | inr h2 => exact Or.inr h2
      | inl h1 =>
        cases mem_cons_cases h1 with
        | inr h3 => exact Or.inl h3
        | inl q =>
          rw [q]
          refine Or.inr (And.intro (fun _ => ?_) (fun f => Bool.noConfusion f))
          cases anyL_ex _ p e with
          | intro b hb => exact Exists.intro b (And.intro hb.1 (beq_eq _ _ hb.2))
    | false =>
      rw [e] at hx'
      cases mem_brsP i x _ hx' with
      | intro j hj =>
        cases hj with
        | intro t ht =>
          cases ht.2 with
          | intro y0 hy0 =>
            have tq := (mkCh_inch _ j t (frH Hl p) ht.1).2
            rw [tq] at hy0
            have hv2 : forall v, v ∈ vtx tau -> v ∈ vs \/ Mat v ((i, j) :: p) := fun v hv' => by
              cases hv v hv' with
              | inr h2 => exact Or.inr (mat_cons v p (i, j) h2)
              | inl h1 =>
                cases mem_cons_cases h1 with
                | inr h3 => exact Or.inl h3
                | inl q =>
                  rw [q]
                  exact Or.inr (And.intro (fun _ => Exists.intro (i, j) (And.intro (List.Mem.head p) rfl))
                    (fun f => Bool.noConfusion f))
            rw [hy0.2]
            cases qv_br Pg Hl k tau vs ((i, j) :: p) hv2 y0 hy0.1 with
            | inl a1 =>
              refine Or.inl (And.intro a1.1 (fun a ha => ?_))
              cases a1.2 a ha with
              | inl b1 => exact Or.inl (List.Mem.tail _ b1)
              | inr b2 =>
                cases mem_cons_cases b2 with
                | inl q => rw [q]; exact Or.inl (List.Mem.head _)
                | inr h3 => exact Or.inr h3
            | inr a2 =>
              cases a2 with
              | intro p' hp' =>
                cases hp' with
                | intro y hy =>
                  refine Or.inr (Exists.intro p' (Exists.intro y (And.intro hy.1 (And.intro hy.2.1
                    (And.intro (fun a ha => List.Mem.tail _ (hy.2.2.1 a ha)) (And.intro (fun a ha => ?_) hy.2.2.2.2))))))
                  cases hy.2.2.2.1 a ha with
                  | inl b1 => exact Or.inl (List.Mem.tail _ b1)
                  | inr b2 =>
                    cases mem_cons_cases b2 with
                    | inl q => rw [q]; exact Or.inl (List.Mem.head _)
                    | inr h3 => exact Or.inr h3
  | (false, j) :: vs, p, hv, x, hx => by
    have hx' : x ∈ brs (bsel (usedH p j) (qv Pg Hl k tau vs p)
      (.qh j (mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) (frP Pg p)))) := hx
    cases e : usedH p j with
    | true =>
      rw [e] at hx'
      refine qv_br Pg Hl k tau vs p (fun v hv' => ?_) x hx'
      cases hv v hv' with
      | inr h2 => exact Or.inr h2
      | inl h1 =>
        cases mem_cons_cases h1 with
        | inr h3 => exact Or.inl h3
        | inl q =>
          rw [q]
          refine Or.inr (And.intro (fun f => Bool.noConfusion f) (fun _ => ?_))
          cases anyL_ex _ p e with
          | intro b hb => exact Exists.intro b (And.intro hb.1 (beq_eq _ _ hb.2))
    | false =>
      rw [e] at hx'
      cases mem_brsH j x _ hx' with
      | intro i hi =>
        cases hi with
        | intro t ht =>
          cases ht.2 with
          | intro y0 hy0 =>
            have tq := (mkCh_inch _ i t (frP Pg p) ht.1).2
            rw [tq] at hy0
            have hv2 : forall v, v ∈ vtx tau -> v ∈ vs \/ Mat v ((i, j) :: p) := fun v hv' => by
              cases hv v hv' with
              | inr h2 => exact Or.inr (mat_cons v p (i, j) h2)
              | inl h1 =>
                cases mem_cons_cases h1 with
                | inr h3 => exact Or.inl h3
                | inl q =>
                  rw [q]
                  exact Or.inr (And.intro (fun f => Bool.noConfusion f)
                    (fun _ => Exists.intro (i, j) (And.intro (List.Mem.head p) rfl)))
            rw [hy0.2]
            cases qv_br Pg Hl k tau vs ((i, j) :: p) hv2 y0 hy0.1 with
            | inl a1 =>
              refine Or.inl (And.intro a1.1 (fun a ha => ?_))
              cases a1.2 a ha with
              | inl b1 => exact Or.inl (List.Mem.tail _ b1)
              | inr b2 =>
                cases mem_cons_cases b2 with
                | inl q => rw [q]; exact Or.inl (List.Mem.head _)
                | inr h3 => exact Or.inr h3
            | inr a2 =>
              cases a2 with
              | intro p' hp' =>
                cases hp' with
                | intro y hy =>
                  refine Or.inr (Exists.intro p' (Exists.intro y (And.intro hy.1 (And.intro hy.2.1
                    (And.intro (fun a ha => List.Mem.tail _ (hy.2.2.1 a ha)) (And.intro (fun a ha => ?_) hy.2.2.2.2))))))
                  cases hy.2.2.2.1 a ha with
                  | inl b1 => exact Or.inl (List.Mem.tail _ b1)
                  | inr b2 =>
                    cases mem_cons_cases b2 with
                    | inl q => rw [q]; exact Or.inl (List.Mem.head _)
                    | inr h3 => exact Or.inr h3

/-- The branches of the canonical tree. -/
theorem ct_br (Pg Hl : List Nat) : forall (G : List (List (Nat × Nat))) (p : List (Nat × Nat)) (x : List (Nat × Nat) × Bool),
    x ∈ brs (ct Pg Hl G p) ->
    (x.2 = true -> Exists fun tau => tau ∈ G /\ forall a, a ∈ tau -> a ∈ x.1 \/ a ∈ p) /\
    (x.2 = false -> forall tau, tau ∈ G -> Exists fun a => a ∈ tau /\ Exists fun b => (b ∈ x.1 \/ b ∈ p) /\ Not (Cons a b))
  | [], p, x, hx => by
    have hx' : x ∈ [(([] : List (Nat × Nat)), false)] := hx
    cases mem_cons_cases hx' with
    | inr h2 => exact nomatch h2
    | inl ex =>
      rw [ex]
      exact And.intro (fun f => Bool.noConfusion f) (fun _ tau ht => nomatch ht)
  | tau :: G, p, x, hx => by
    have hx' : x ∈ brs (bsel (consB p tau) (qv Pg Hl (fun p' => ct Pg Hl G p') tau (vtx tau) p) (ct Pg Hl G p)) := hx
    cases e : consB p tau with
    | false =>
      rw [e] at hx'
      have ih := ct_br Pg Hl G p x hx'
      refine And.intro (fun t => ?_) (fun f tau' ht' => ?_)
      · cases ih.1 t with
        | intro tau' h' => exact Exists.intro tau' (And.intro (List.Mem.tail _ h'.1) h'.2)
      · cases mem_cons_cases ht' with
        | inr h2 => exact ih.2 f tau' h2
        | inl q =>
          rw [q]
          cases consB_false p tau e with
          | intro a ha =>
            cases ha.2 with
            | intro b hb => exact Exists.intro a (And.intro ha.1 (Exists.intro b (And.intro (Or.inr hb.1) hb.2)))
    | true =>
      rw [e] at hx'
      cases qv_br Pg Hl (fun p' => ct Pg Hl G p') tau (vtx tau) p (fun v hv => Or.inl hv) x hx' with
      | inl a1 =>
        exact And.intro (fun _ => Exists.intro tau (And.intro (List.Mem.head G) a1.2))
          (fun f => absurd (a1.1.symm.trans f) (fun q => Bool.noConfusion q))
      | inr a2 =>
        cases a2 with
        | intro p' hp' =>
          cases hp' with
          | intro y hy =>
            have ih := ct_br Pg Hl G p' y hy.1
            refine And.intro (fun t => ?_) (fun f tau' ht' => ?_)
            · cases ih.1 (hy.2.1.trans t) with
              | intro tau' h' =>
                refine Exists.intro tau' (And.intro (List.Mem.tail _ h'.1) (fun a ha => ?_))
                cases h'.2 a ha with
                | inl b1 => exact Or.inl (hy.2.2.1 a b1)
                | inr b2 => exact hy.2.2.2.1 a b2
            · cases mem_cons_cases ht' with
              | inl q =>
                rw [q]
                cases hy.2.2.2.2 with
                | intro a ha =>
                  cases ha.2 with
                  | intro b hb => exact Exists.intro a (And.intro ha.1 (Exists.intro b (And.intro (hy.2.2.2.1 b hb.1) hb.2)))
              | inr h2 =>
                cases ih.2 (hy.2.1.trans f) tau' h2 with
                | intro a ha =>
                  cases ha.2 with
                  | intro b hb =>
                    refine Exists.intro a (And.intro ha.1 (Exists.intro b (And.intro ?_ hb.2)))
                    cases hb.1 with
                    | inl b1 => exact Or.inl (hy.2.2.1 b b1)
                    | inr b2 => exact hy.2.2.2.1 b b2

/-- E3 at the root: a true branch contains a term. -/
theorem ct_E3 (Pg Hl : List Nat) (G : List (List (Nat × Nat))) (x : List (Nat × Nat)) (hx : (x, true) ∈ brs (ct Pg Hl G [])) :
    Exists fun tau => tau ∈ G /\ forall a, a ∈ tau -> a ∈ x := by
  cases (ct_br Pg Hl G [] (x, true) hx).1 rfl with
  | intro tau ht =>
    refine Exists.intro tau (And.intro ht.1 (fun a ha => ?_))
    cases ht.2 a ha with
    | inl b1 => exact b1
    | inr b2 => exact nomatch b2

/-- E4 at the root: a false branch is incompatible with every term. -/
theorem ct_E4 (Pg Hl : List Nat) (G : List (List (Nat × Nat))) (x : List (Nat × Nat)) (hx : (x, false) ∈ brs (ct Pg Hl G [])) :
    forall tau, tau ∈ G -> Not (Compat x tau) := fun tau ht hc => by
  cases (ct_br Pg Hl G [] (x, false) hx).2 rfl tau ht with
  | intro a ha =>
    cases ha.2 with
    | intro b hb =>
      cases hb.1 with
      | inl b1 => exact hb.2 (cons_symm b a (hc b b1 a ha.1))
      | inr b2 => exact nomatch b2

end Found.Pnp142

#print axioms Found.Pnp142.and_l
#print axioms Found.Pnp142.and_r
#print axioms Found.Pnp142.allP_mem
#print axioms Found.Pnp142.allP_false
#print axioms Found.Pnp142.eqP_eq
#print axioms Found.Pnp142.memP_mem
#print axioms Found.Pnp142.memP_false
#print axioms Found.Pnp142.subB_mem
#print axioms Found.Pnp142.subB_false
#print axioms Found.Pnp142.consPB_false
#print axioms Found.Pnp142.consB_false
#print axioms Found.Pnp142.mat_cons
#print axioms Found.Pnp142.end_inc
#print axioms Found.Pnp142.qv_br
#print axioms Found.Pnp142.ct_br
#print axioms Found.Pnp142.ct_E3
#print axioms Found.Pnp142.ct_E4
