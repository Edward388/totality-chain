/-
  T330 piece 137. found/Pnp137 -- well-formed matching decision trees (proof complexity ladder,
  step 3: bounded-depth Frege and the pigeonhole principle).

  WF Pg Hl p t says that t is a matching decision tree below the path p over pigeons Pg and
  holes Hl: a queried pigeon (hole) is in Pg (Hl) and not used by p, the answers of a query are
  in Hl (Pg), not used by p and pairwise different, every unused hole (pigeon) is an answer,
  and every child is well formed below the path extended by its pair. Proved:
    * wf_ind: induction over well-formed trees (one mutual recursion for all later uses);
    * wfp_child, wfh_child: facts about the answer of a child;
    * inch_uniqP, inch_uniqH: an answer has only one child;
    * mt_cons, mt_sub: extending and shrinking matchings;
    * br_mt: every branch together with p is a matching;
    * br_inc: branches with different leaf labels are incompatible.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp136

namespace Found.Pnp137

open Found.Pnp115 (mem_cons_cases beq_eq)
open Found.Pnp133 (Cons Compat Mt compat_mono ne_of_beq_false)
open Found.Pnp136 (MT MTL brs brsP brsH InCh mem_brsP mem_brsH)

mutual
def WF (Pg Hl : List Nat) (p : List (Nat × Nat)) : MT -> Prop
  | .leaf _ => True
  | .qp i ch => i ∈ Pg /\ (forall q, q ∈ p -> Not (q.1 = i)) /\ WFP Pg Hl p i ch /\
      (forall j, j ∈ Hl -> (forall q, q ∈ p -> Not (q.2 = j)) -> Exists fun t => InCh j t ch)
  | .qh j ch => j ∈ Hl /\ (forall q, q ∈ p -> Not (q.2 = j)) /\ WFH Pg Hl p j ch /\
      (forall i, i ∈ Pg -> (forall q, q ∈ p -> Not (q.1 = i)) -> Exists fun t => InCh i t ch)
def WFP (Pg Hl : List Nat) (p : List (Nat × Nat)) (i : Nat) : MTL -> Prop
  | .nil => True
  | .cons j t rest => j ∈ Hl /\ (forall q, q ∈ p -> Not (q.2 = j)) /\ (forall t', Not (InCh j t' rest)) /\
      WF Pg Hl ((i, j) :: p) t /\ WFP Pg Hl p i rest
def WFH (Pg Hl : List Nat) (p : List (Nat × Nat)) (j : Nat) : MTL -> Prop
  | .nil => True
  | .cons i t rest => i ∈ Pg /\ (forall q, q ∈ p -> Not (q.1 = i)) /\ (forall t', Not (InCh i t' rest)) /\
      WF Pg Hl ((i, j) :: p) t /\ WFH Pg Hl p j rest
end

mutual
theorem wf_ind (Pg Hl : List Nat) (Q : List (Nat × Nat) -> MT -> Prop)
    (hl : forall p b, Q p (MT.leaf b))
    (hp : forall p i ch, WF Pg Hl p (MT.qp i ch) -> (forall j t, InCh j t ch -> Q ((i, j) :: p) t) -> Q p (MT.qp i ch))
    (hh : forall p j ch, WF Pg Hl p (MT.qh j ch) -> (forall i t, InCh i t ch -> Q ((i, j) :: p) t) -> Q p (MT.qh j ch)) :
    forall (t : MT) (p : List (Nat × Nat)), WF Pg Hl p t -> Q p t
  | .leaf b, p, _ => hl p b
  | .qp i ch, p, h => hp p i ch h (wf_indP Pg Hl Q hl hp hh ch p i h.2.2.1)
  | .qh j ch, p, h => hh p j ch h (wf_indH Pg Hl Q hl hp hh ch p j h.2.2.1)
theorem wf_indP (Pg Hl : List Nat) (Q : List (Nat × Nat) -> MT -> Prop)
    (hl : forall p b, Q p (MT.leaf b))
    (hp : forall p i ch, WF Pg Hl p (MT.qp i ch) -> (forall j t, InCh j t ch -> Q ((i, j) :: p) t) -> Q p (MT.qp i ch))
    (hh : forall p j ch, WF Pg Hl p (MT.qh j ch) -> (forall i t, InCh i t ch -> Q ((i, j) :: p) t) -> Q p (MT.qh j ch)) :
    forall (ch : MTL) (p : List (Nat × Nat)) (i : Nat), WFP Pg Hl p i ch ->
    forall j t, InCh j t ch -> Q ((i, j) :: p) t
  | .nil, _, _, _, _, _, hin => False.elim hin
  | .cons j' t' rest, p, i, h, j, t, hin => by
    cases hin with
    | inl e => rw [e.1, e.2]; exact wf_ind Pg Hl Q hl hp hh t' ((i, j') :: p) h.2.2.2.1
    | inr h2 => exact wf_indP Pg Hl Q hl hp hh rest p i h.2.2.2.2 j t h2
theorem wf_indH (Pg Hl : List Nat) (Q : List (Nat × Nat) -> MT -> Prop)
    (hl : forall p b, Q p (MT.leaf b))
    (hp : forall p i ch, WF Pg Hl p (MT.qp i ch) -> (forall j t, InCh j t ch -> Q ((i, j) :: p) t) -> Q p (MT.qp i ch))
    (hh : forall p j ch, WF Pg Hl p (MT.qh j ch) -> (forall i t, InCh i t ch -> Q ((i, j) :: p) t) -> Q p (MT.qh j ch)) :
    forall (ch : MTL) (p : List (Nat × Nat)) (j : Nat), WFH Pg Hl p j ch ->
    forall i t, InCh i t ch -> Q ((i, j) :: p) t
  | .nil, _, _, _, _, _, hin => False.elim hin
  | .cons i' t' rest, p, j, h, i, t, hin => by
    cases hin with
    | inl e => rw [e.1, e.2]; exact wf_ind Pg Hl Q hl hp hh t' ((i', j) :: p) h.2.2.2.1
    | inr h2 => exact wf_indH Pg Hl Q hl hp hh rest p j h.2.2.2.2 i t h2
end

theorem wfp_child (Pg Hl : List Nat) (p : List (Nat × Nat)) (i j : Nat) (t : MT) : forall ch : MTL,
    WFP Pg Hl p i ch -> InCh j t ch -> j ∈ Hl /\ (forall q, q ∈ p -> Not (q.2 = j))
  | .nil, _, hin => False.elim hin
  | .cons j' t' rest, h, hin => by
    cases hin with
    | inl e => rw [e.1]; exact And.intro h.1 h.2.1
    | inr h2 => exact wfp_child Pg Hl p i j t rest h.2.2.2.2 h2

theorem wfh_child (Pg Hl : List Nat) (p : List (Nat × Nat)) (i j : Nat) (t : MT) : forall ch : MTL,
    WFH Pg Hl p j ch -> InCh i t ch -> i ∈ Pg /\ (forall q, q ∈ p -> Not (q.1 = i))
  | .nil, _, hin => False.elim hin
  | .cons i' t' rest, h, hin => by
    cases hin with
    | inl e => rw [e.1]; exact And.intro h.1 h.2.1
    | inr h2 => exact wfh_child Pg Hl p i j t rest h.2.2.2.2 h2

theorem inch_uniqP (Pg Hl : List Nat) (p : List (Nat × Nat)) (i j : Nat) (t1 t2 : MT) : forall ch : MTL,
    WFP Pg Hl p i ch -> InCh j t1 ch -> InCh j t2 ch -> t1 = t2
  | .nil, _, h1, _ => False.elim h1
  | .cons j' t' rest, h, h1, h2 => by
    cases h1 with
    | inl e1 =>
      cases h2 with
      | inl e2 => exact e1.2.trans e2.2.symm
      | inr r2 => rw [e1.1] at r2; exact absurd r2 (h.2.2.1 t2)
    | inr r1 =>
      cases h2 with
      | inl e2 => rw [e2.1] at r1; exact absurd r1 (h.2.2.1 t1)
      | inr r2 => exact inch_uniqP Pg Hl p i j t1 t2 rest h.2.2.2.2 r1 r2

theorem inch_uniqH (Pg Hl : List Nat) (p : List (Nat × Nat)) (i j : Nat) (t1 t2 : MT) : forall ch : MTL,
    WFH Pg Hl p j ch -> InCh i t1 ch -> InCh i t2 ch -> t1 = t2
  | .nil, _, h1, _ => False.elim h1
  | .cons i' t' rest, h, h1, h2 => by
    cases h1 with
    | inl e1 =>
      cases h2 with
      | inl e2 => exact e1.2.trans e2.2.symm
      | inr r2 => rw [e1.1] at r2; exact absurd r2 (h.2.2.1 t2)
    | inr r1 =>
      cases h2 with
      | inl e2 => rw [e2.1] at r1; exact absurd r1 (h.2.2.1 t1)
      | inr r2 => exact inch_uniqH Pg Hl p i j t1 t2 rest h.2.2.2.2 r1 r2

theorem mt_sub (Pg Hl : List Nat) (a b : List (Nat × Nat)) (hb : Mt Pg Hl b) (h : forall x, x ∈ a -> x ∈ b) : Mt Pg Hl a :=
  Mt.mk (fun x hx => hb.rng x (h x hx)) (fun x hx y hy => hb.cons x (h x hx) y (h y hy))

theorem mt_cons (Pg Hl : List Nat) (p : List (Nat × Nat)) (hp : Mt Pg Hl p) (i j : Nat) (hi : i ∈ Pg) (hj : j ∈ Hl)
    (ni : forall q, q ∈ p -> Not (q.1 = i)) (nj : forall q, q ∈ p -> Not (q.2 = j)) : Mt Pg Hl ((i, j) :: p) := by
  refine Mt.mk (fun x hx => ?_) (fun x hx y hy => ?_)
  · cases mem_cons_cases hx with
    | inl e => rw [e]; exact And.intro hi hj
    | inr h2 => exact hp.rng x h2
  · cases mem_cons_cases hx with
    | inl ex =>
      cases mem_cons_cases hy with
      | inl ey => rw [ex, ey]; exact And.intro (fun _ => rfl) (fun _ => rfl)
      | inr hy2 =>
        rw [ex]
        exact And.intro (fun a => absurd a.symm (ni y hy2)) (fun b => absurd b.symm (nj y hy2))
    | inr hx2 =>
      cases mem_cons_cases hy with
      | inl ey =>
        rw [ey]
        exact And.intro (fun a => absurd a (ni x hx2)) (fun b => absurd b (nj x hx2))
      | inr hy2 => exact hp.cons x hx2 y hy2

/-- Every branch together with the path is a matching. -/
theorem br_mt (Pg Hl : List Nat) : forall (t : MT) (p : List (Nat × Nat)), WF Pg Hl p t ->
    Mt Pg Hl p -> forall x, x ∈ brs t -> Mt Pg Hl (x.1 ++ p) := by
  refine wf_ind Pg Hl (fun p t => Mt Pg Hl p -> forall x, x ∈ brs t -> Mt Pg Hl (x.1 ++ p)) ?_ ?_ ?_
  · intro p b hm x hx
    cases mem_cons_cases hx with
    | inl e => rw [e]; exact hm
    | inr h2 => exact nomatch h2
  · intro p i ch h ih hm x hx
    cases mem_brsP i x ch hx with
    | intro j hj =>
      cases hj with
      | intro t ht =>
        cases ht.2 with
        | intro y hy =>
          have c := wfp_child Pg Hl p i j t ch h.2.2.1 ht.1
          have m := ih j t ht.1 (mt_cons Pg Hl p hm i j h.1 c.1 h.2.1 c.2) y hy.1
          rw [hy.2]
          refine mt_sub Pg Hl _ _ m (fun z hz => ?_)
          cases mem_cons_cases hz with
          | inl e => rw [e]; exact Found.Pnp116.mem_app_r _ _ _ (List.Mem.head p)
          | inr h2 =>
            cases Found.Pnp116.mem_app z _ _ h2 with
            | inl a => exact Found.Pnp116.mem_app_l _ _ _ a
            | inr b => exact Found.Pnp116.mem_app_r _ _ _ (List.Mem.tail _ b)
  · intro p j ch h ih hm x hx
    cases mem_brsH j x ch hx with
    | intro i hi =>
      cases hi with
      | intro t ht =>
        cases ht.2 with
        | intro y hy =>
          have c := wfh_child Pg Hl p i j t ch h.2.2.1 ht.1
          have m := ih i t ht.1 (mt_cons Pg Hl p hm i j c.1 h.1 c.2 h.2.1) y hy.1
          rw [hy.2]
          refine mt_sub Pg Hl _ _ m (fun z hz => ?_)
          cases mem_cons_cases hz with
          | inl e => rw [e]; exact Found.Pnp116.mem_app_r _ _ _ (List.Mem.head p)
          | inr h2 =>
            cases Found.Pnp116.mem_app z _ _ h2 with
            | inl a => exact Found.Pnp116.mem_app_l _ _ _ a
            | inr b => exact Found.Pnp116.mem_app_r _ _ _ (List.Mem.tail _ b)

theorem compat_cons (a : Nat × Nat) (s t : List (Nat × Nat)) (h : Compat (a :: s) (a :: t)) : Compat s t :=
  compat_mono _ _ _ _ h (fun _ hx => List.Mem.tail a hx) (fun _ hy => List.Mem.tail a hy)

/-- Branches with different leaf labels are incompatible. -/
theorem br_inc (Pg Hl : List Nat) : forall (t : MT) (p : List (Nat × Nat)), WF Pg Hl p t ->
    forall x y, x ∈ brs t -> y ∈ brs t -> Not (x.2 = y.2) -> Not (Compat x.1 y.1) := by
  refine wf_ind Pg Hl (fun p t => forall x y, x ∈ brs t -> y ∈ brs t -> Not (x.2 = y.2) -> Not (Compat x.1 y.1)) ?_ ?_ ?_
  · intro p b x y hx hy hne _
    cases mem_cons_cases hx with
    | inr h2 => exact nomatch h2
    | inl ex =>
      cases mem_cons_cases hy with
      | inr h2 => exact nomatch h2
      | inl ey => rw [ex, ey] at hne; exact hne rfl
  · intro p i ch h ih x y hx hy hne hc
    cases mem_brsP i x ch hx with
    | intro j1 hj1 =>
      cases hj1 with
      | intro t1 ht1 =>
        cases ht1.2 with
        | intro x' hx' =>
          cases mem_brsP i y ch hy with
          | intro j2 hj2 =>
            cases hj2 with
            | intro t2 ht2 =>
              cases ht2.2 with
              | intro y' hy' =>
                rw [hx'.2, hy'.2] at hc
                rw [hx'.2, hy'.2] at hne
                cases e : Nat.beq j1 j2 with
                | false =>
                  have c := hc (i, j1) (List.Mem.head _) (i, j2) (List.Mem.head _)
                  exact ne_of_beq_false _ _ e (c.1 rfl)
                | true =>
                  have q := beq_eq _ _ e
                  rw [<- q] at ht2 hc
                  have tq := inch_uniqP Pg Hl p i j1 t1 t2 ch h.2.2.1 ht1.1 ht2.1
                  rw [<- tq] at hy'
                  exact ih j1 t1 ht1.1 x' y' hx'.1 hy'.1 hne (compat_cons _ _ _ hc)
  · intro p j ch h ih x y hx hy hne hc
    cases mem_brsH j x ch hx with
    | intro i1 hi1 =>
      cases hi1 with
      | intro t1 ht1 =>
        cases ht1.2 with
        | intro x' hx' =>
          cases mem_brsH j y ch hy with
          | intro i2 hi2 =>
            cases hi2 with
            | intro t2 ht2 =>
              cases ht2.2 with
              | intro y' hy' =>
                rw [hx'.2, hy'.2] at hc
                rw [hx'.2, hy'.2] at hne
                cases e : Nat.beq i1 i2 with
                | false =>
                  have c := hc (i1, j) (List.Mem.head _) (i2, j) (List.Mem.head _)
                  exact ne_of_beq_false _ _ e (c.2 rfl)
                | true =>
                  have q := beq_eq _ _ e
                  rw [<- q] at ht2 hc
                  have tq := inch_uniqH Pg Hl p i1 j t1 t2 ch h.2.2.1 ht1.1 ht2.1
                  rw [<- tq] at hy'
                  exact ih i1 t1 ht1.1 x' y' hx'.1 hy'.1 hne (compat_cons _ _ _ hc)

end Found.Pnp137

#print axioms Found.Pnp137.wf_ind
#print axioms Found.Pnp137.wf_indP
#print axioms Found.Pnp137.wf_indH
#print axioms Found.Pnp137.wfp_child
#print axioms Found.Pnp137.wfh_child
#print axioms Found.Pnp137.inch_uniqP
#print axioms Found.Pnp137.inch_uniqH
#print axioms Found.Pnp137.mt_sub
#print axioms Found.Pnp137.mt_cons
#print axioms Found.Pnp137.br_mt
#print axioms Found.Pnp137.compat_cons
#print axioms Found.Pnp137.br_inc
