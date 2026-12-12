/-
  T330 piece 141. found/Pnp141 -- the canonical matching decision tree of a matching DNF
  (proof complexity ladder, step 3: bounded-depth Frege).

  A matching DNF is a list G of terms (matchings). ct G p processes the terms in order along
  the path p: a term inconsistent with p is skipped; for the first consistent term tau the
  vertices of tau (its pigeons and holes, vtx tau) not yet matched in p are queried one by one
  (qv), each query branching over all free holes (frH) or free pigeons (frP); when all are
  answered, the leaf is true if tau lies in the path, otherwise the next terms are processed;
  with no terms left the leaf is false. Proved:
    * filt, mem_filt, filt_mem, dist_filt: filtering a list;
    * mkCh, inch_mkCh, mkCh_inch, wfp_mkCh, wfh_mkCh: child lists from a function;
    * mem_vtx_p, mem_vtx_h: the vertices of a term;
    * qv_wf, ct_wf: the canonical tree is well formed below every path.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp140

namespace Found.Pnp141

open Found.Pnp115 (anyL mem_cons_cases beq_eq)
open Found.Pnp116 (mem_app)
open Found.Pnp119 (cm mem_cm)
open Found.Pnp123 (Dist)
open Found.Pnp133 (Cons)
open Found.Pnp135 (none_of_anyL)
open Found.Pnp136 (MT MTL InCh)
open Found.Pnp137 (WF WFP WFH)
open Found.Pnp139 (bsel usedP usedH)
open Found.Pnp140 (usedH_false usedP_false)

def filt (p : Nat -> Bool) : List Nat -> List Nat
  | [] => []
  | a :: l => bsel (p a) (a :: filt p l) (filt p l)

theorem mem_filt (p : Nat -> Bool) (x : Nat) : forall l : List Nat, x ∈ filt p l -> x ∈ l /\ p x = true
  | [], h => nomatch h
  | a :: l, h => by
    have h' : x ∈ bsel (p a) (a :: filt p l) (filt p l) := h
    cases e : p a with
    | true =>
      rw [e] at h'
      cases mem_cons_cases h' with
      | inl q => rw [q]; exact And.intro (List.Mem.head l) e
      | inr h2 =>
        have r := mem_filt p x l h2
        exact And.intro (List.Mem.tail a r.1) r.2
    | false =>
      rw [e] at h'
      have r := mem_filt p x l h'
      exact And.intro (List.Mem.tail a r.1) r.2

theorem filt_mem (p : Nat -> Bool) (x : Nat) (hx : p x = true) : forall l : List Nat, x ∈ l -> x ∈ filt p l
  | [], h => nomatch h
  | a :: l, h => by
    show x ∈ bsel (p a) (a :: filt p l) (filt p l)
    cases mem_cons_cases h with
    | inl q =>
      rw [<- q, hx]
      exact List.Mem.head _
    | inr h2 =>
      cases p a with
      | true => exact List.Mem.tail a (filt_mem p x hx l h2)
      | false => exact filt_mem p x hx l h2

theorem dist_filt (p : Nat -> Bool) : forall l : List Nat, Dist l -> Dist (filt p l)
  | [], _ => True.intro
  | a :: l, h => by
    show Found.Pnp115.Pw (fun a b => Not (a = b)) (bsel (p a) (a :: filt p l) (filt p l))
    cases p a with
    | true => exact And.intro (fun b hb => h.1 b (mem_filt p b l hb).1) (dist_filt p l h.2)
    | false => exact dist_filt p l h.2

def mkCh (f : Nat -> MT) : List Nat -> MTL
  | [] => .nil
  | a :: l => .cons a (f a) (mkCh f l)

theorem inch_mkCh (f : Nat -> MT) (a : Nat) : forall l : List Nat, a ∈ l -> InCh a (f a) (mkCh f l)
  | [], h => nomatch h
  | b :: l, h => by
    cases mem_cons_cases h with
    | inl q => rw [q]; exact Or.inl (And.intro rfl rfl)
    | inr h2 => exact Or.inr (inch_mkCh f a l h2)

theorem mkCh_inch (f : Nat -> MT) (a : Nat) (t : MT) : forall l : List Nat, InCh a t (mkCh f l) -> a ∈ l /\ t = f a
  | [], h => False.elim h
  | b :: l, h => by
    cases h with
    | inl e => rw [e.1]; exact And.intro (List.Mem.head l) e.2
    | inr h2 =>
      have r := mkCh_inch f a t l h2
      exact And.intro (List.Mem.tail b r.1) r.2

theorem wfp_mkCh (Pg Hl : List Nat) (p : List (Nat × Nat)) (i : Nat) (f : Nat -> MT) : forall l : List Nat,
    Dist l -> (forall j, j ∈ l -> j ∈ Hl /\ (forall q, q ∈ p -> Not (q.2 = j)) /\ WF Pg Hl ((i, j) :: p) (f j)) ->
    WFP Pg Hl p i (mkCh f l)
  | [], _, _ => True.intro
  | a :: l, hd, h => by
    have ha := h a (List.Mem.head l)
    refine And.intro ha.1 (And.intro ha.2.1 (And.intro (fun t' hin => ?_) (And.intro ha.2.2
      (wfp_mkCh Pg Hl p i f l hd.2 (fun j hj => h j (List.Mem.tail a hj))))))
    exact hd.1 a (mkCh_inch f a t' l hin).1 rfl

theorem wfh_mkCh (Pg Hl : List Nat) (p : List (Nat × Nat)) (j : Nat) (f : Nat -> MT) : forall l : List Nat,
    Dist l -> (forall i, i ∈ l -> i ∈ Pg /\ (forall q, q ∈ p -> Not (q.1 = i)) /\ WF Pg Hl ((i, j) :: p) (f i)) ->
    WFH Pg Hl p j (mkCh f l)
  | [], _, _ => True.intro
  | a :: l, hd, h => by
    have ha := h a (List.Mem.head l)
    refine And.intro ha.1 (And.intro ha.2.1 (And.intro (fun t' hin => ?_) (And.intro ha.2.2
      (wfh_mkCh Pg Hl p j f l hd.2 (fun i hi => h i (List.Mem.tail a hi))))))
    exact hd.1 a (mkCh_inch f a t' l hin).1 rfl

/-! The canonical tree. -/

def vtx (tau : List (Nat × Nat)) : List (Bool × Nat) := cm (fun x : Nat × Nat => [(true, x.1), (false, x.2)]) tau

def frH (Hl : List Nat) (p : List (Nat × Nat)) : List Nat := filt (fun j => !(usedH p j)) Hl
def frP (Pg : List Nat) (p : List (Nat × Nat)) : List Nat := filt (fun i => !(usedP p i)) Pg

def allP {α : Type} (g : α -> Bool) : List α -> Bool
  | [] => true
  | a :: l => g a && allP g l

def eqP (a b : Nat × Nat) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2 b.2
def memP (a : Nat × Nat) (p : List (Nat × Nat)) : Bool := anyL (eqP a) p
def subB (tau p : List (Nat × Nat)) : Bool := allP (fun a => memP a p) tau

def consPB (a b : Nat × Nat) : Bool := match Nat.beq a.1 b.1, Nat.beq a.2 b.2 with
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

def consB (p tau : List (Nat × Nat)) : Bool := allP (fun a => allP (fun b => consPB a b) p) tau

def qv (Pg Hl : List Nat) (k : List (Nat × Nat) -> MT) (tau : List (Nat × Nat)) :
    List (Bool × Nat) -> List (Nat × Nat) -> MT
  | [], p => bsel (subB tau p) (.leaf true) (k p)
  | (true, i) :: vs, p => bsel (usedP p i) (qv Pg Hl k tau vs p)
      (.qp i (mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) (frH Hl p)))
  | (false, j) :: vs, p => bsel (usedH p j) (qv Pg Hl k tau vs p)
      (.qh j (mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) (frP Pg p)))

def ct (Pg Hl : List Nat) : List (List (Nat × Nat)) -> List (Nat × Nat) -> MT
  | [], _ => .leaf false
  | tau :: G, p => bsel (consB p tau) (qv Pg Hl (fun p' => ct Pg Hl G p') tau (vtx tau) p) (ct Pg Hl G p)

theorem mem_vtx_p (tau : List (Nat × Nat)) (i : Nat) (h : (true, i) ∈ vtx tau) : Exists fun a => a ∈ tau /\ a.1 = i := by
  cases mem_cm _ _ tau h with
  | intro a ha =>
    refine Exists.intro a (And.intro ha.1 ?_)
    cases mem_cons_cases ha.2 with
    | inl e => exact (congrArg Prod.snd e).symm
    | inr h2 =>
      cases mem_cons_cases h2 with
      | inl e => exact Bool.noConfusion (congrArg Prod.fst e)
      | inr h3 => exact nomatch h3

theorem mem_vtx_h (tau : List (Nat × Nat)) (j : Nat) (h : (false, j) ∈ vtx tau) : Exists fun a => a ∈ tau /\ a.2 = j := by
  cases mem_cm _ _ tau h with
  | intro a ha =>
    refine Exists.intro a (And.intro ha.1 ?_)
    cases mem_cons_cases ha.2 with
    | inl e => exact Bool.noConfusion (congrArg Prod.fst e)
    | inr h2 =>
      cases mem_cons_cases h2 with
      | inl e => exact (congrArg Prod.snd e).symm
      | inr h3 => exact nomatch h3

theorem not_not_used (b : Bool) (h : (!b) = true) : b = false := by
  cases b with
  | true => exact Bool.noConfusion h
  | false => rfl

/-- The query tree of a term is well formed below every path. -/
theorem qv_wf (Pg Hl : List Nat) (dP : Dist Pg) (dH : Dist Hl) (k : List (Nat × Nat) -> MT)
    (hk : forall p', WF Pg Hl p' (k p')) (tau : List (Nat × Nat)) (ht : forall a, a ∈ tau -> a.1 ∈ Pg /\ a.2 ∈ Hl) :
    forall vs : List (Bool × Nat), (forall v, v ∈ vs -> v ∈ vtx tau) -> forall p, WF Pg Hl p (qv Pg Hl k tau vs p)
  | [], _, p => by
    show WF Pg Hl p (bsel (subB tau p) (.leaf true) (k p))
    cases subB tau p with
    | true => exact True.intro
    | false => exact hk p
  | (true, i) :: vs, hv, p => by
    show WF Pg Hl p (bsel (usedP p i) (qv Pg Hl k tau vs p)
      (.qp i (mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) (frH Hl p))))
    have hvs : forall v, v ∈ vs -> v ∈ vtx tau := fun v hv' => hv v (List.Mem.tail _ hv')
    cases e : usedP p i with
    | true => exact qv_wf Pg Hl dP dH k hk tau ht vs hvs p
    | false =>
      have iP : i ∈ Pg := by
        cases mem_vtx_p tau i (hv _ (List.Mem.head _)) with
        | intro a ha => rw [<- ha.2]; exact (ht a ha.1).1
      refine And.intro iP (And.intro (none_of_anyL Prod.fst i p e) (And.intro ?_ ?_))
      · refine wfp_mkCh Pg Hl p i _ (frH Hl p) (dist_filt _ Hl dH) (fun j hj => ?_)
        have m := mem_filt _ j Hl hj
        exact And.intro m.1 (And.intro (none_of_anyL Prod.snd j p (not_not_used _ m.2))
          (qv_wf Pg Hl dP dH k hk tau ht vs hvs ((i, j) :: p)))
      · intro j hj hu
        exact Exists.intro _ (inch_mkCh _ j (frH Hl p) (filt_mem _ j
          (by show (!(usedH p j)) = true; rw [usedH_false p j hu]; try rfl) Hl hj))
  | (false, j) :: vs, hv, p => by
    show WF Pg Hl p (bsel (usedH p j) (qv Pg Hl k tau vs p)
      (.qh j (mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) (frP Pg p))))
    have hvs : forall v, v ∈ vs -> v ∈ vtx tau := fun v hv' => hv v (List.Mem.tail _ hv')
    cases e : usedH p j with
    | true => exact qv_wf Pg Hl dP dH k hk tau ht vs hvs p
    | false =>
      have jH : j ∈ Hl := by
        cases mem_vtx_h tau j (hv _ (List.Mem.head _)) with
        | intro a ha => rw [<- ha.2]; exact (ht a ha.1).2
      refine And.intro jH (And.intro (none_of_anyL Prod.snd j p e) (And.intro ?_ ?_))
      · refine wfh_mkCh Pg Hl p j _ (frP Pg p) (dist_filt _ Pg dP) (fun i hi => ?_)
        have m := mem_filt _ i Pg hi
        exact And.intro m.1 (And.intro (none_of_anyL Prod.fst i p (not_not_used _ m.2))
          (qv_wf Pg Hl dP dH k hk tau ht vs hvs ((i, j) :: p)))
      · intro i hi hu
        exact Exists.intro _ (inch_mkCh _ i (frP Pg p) (filt_mem _ i
          (by show (!(usedP p i)) = true; rw [usedP_false p i hu]; try rfl) Pg hi))

/-- The canonical tree is well formed below every path. -/
theorem ct_wf (Pg Hl : List Nat) (dP : Dist Pg) (dH : Dist Hl) : forall (G : List (List (Nat × Nat))),
    (forall tau, tau ∈ G -> forall a, a ∈ tau -> a.1 ∈ Pg /\ a.2 ∈ Hl) -> forall p, WF Pg Hl p (ct Pg Hl G p)
  | [], _, _ => True.intro
  | tau :: G, hG, p => by
    show WF Pg Hl p (bsel (consB p tau) (qv Pg Hl (fun p' => ct Pg Hl G p') tau (vtx tau) p) (ct Pg Hl G p))
    have hG' : forall t, t ∈ G -> forall a, a ∈ t -> a.1 ∈ Pg /\ a.2 ∈ Hl := fun t ht => hG t (List.Mem.tail _ ht)
    cases consB p tau with
    | true =>
      exact qv_wf Pg Hl dP dH _ (fun p' => ct_wf Pg Hl dP dH G hG' p') tau (hG tau (List.Mem.head G))
        (vtx tau) (fun v hv => hv) p
    | false => exact ct_wf Pg Hl dP dH G hG' p

end Found.Pnp141

#print axioms Found.Pnp141.mem_filt
#print axioms Found.Pnp141.filt_mem
#print axioms Found.Pnp141.dist_filt
#print axioms Found.Pnp141.inch_mkCh
#print axioms Found.Pnp141.mkCh_inch
#print axioms Found.Pnp141.wfp_mkCh
#print axioms Found.Pnp141.wfh_mkCh
#print axioms Found.Pnp141.mem_vtx_p
#print axioms Found.Pnp141.mem_vtx_h
#print axioms Found.Pnp141.not_not_used
#print axioms Found.Pnp141.qv_wf
#print axioms Found.Pnp141.ct_wf
