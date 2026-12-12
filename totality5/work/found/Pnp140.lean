/-
  T330 piece 140. found/Pnp140 -- the restricted tree is well formed and its branches are the
  branches compatible with the restriction, minus the restriction (proof complexity ladder,
  step 3: bounded-depth Frege).

  Let r be a matching over Pg x Hl whose free pigeons and holes are Pg' and Hl' (RFree), and t
  well formed below a path q. If q lies in r together with a path p' over Pg' x Hl' contained
  in q (Inv), then restr r t is well formed over Pg', Hl' below p', and
    * BrBack: every branch y of restr r t comes from a branch x of t with the same label,
      x inside r together with y, and y inside x;
    * BrFwd: every branch x of t compatible with r gives a branch y of restr r t with the same
      label and y inside x.
  Proved: anyL_none, usedH_false, usedP_false, wfp_restr, wfh_restr, restr_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp139

namespace Found.Pnp140

open Found.Pnp115 (anyL mem_cons_cases beq_eq)
open Found.Pnp122 (anyL_false_all)
open Found.Pnp133 (Cons Compat Mt ne_of_beq_false compat_mono)
open Found.Pnp135 (none_of_anyL)
open Found.Pnp136 (MT MTL brs brsP brsH InCh mem_brsP mem_brsH brsP_of brsH_of)
open Found.Pnp137 (WF WFP WFH wf_ind inch_uniqP inch_uniqH)
open Found.Pnp139 (restr restrSel restrLP restrLH optCase bsel lookP lookH usedP usedH Uniq sel_eq
  lookP_some lookP_none lookH_some lookH_none inch_restrLP inch_restrLH restrLP_inch restrLH_inch)

theorem anyL_none {α : Type} (g : α -> Bool) : forall L : List α, (forall a, a ∈ L -> g a = false) -> anyL g L = false
  | [], _ => rfl
  | a :: L, h => by
    show (g a || anyL g L) = false
    rw [h a (List.Mem.head L), anyL_none g L (fun b hb => h b (List.Mem.tail a hb))]
    try rfl

theorem beq_ne (a b : Nat) (h : Not (a = b)) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (beq_eq a b e) h

theorem usedH_false (r : List (Nat × Nat)) (j : Nat) (h : forall z, z ∈ r -> Not (z.2 = j)) : usedH r j = false :=
  anyL_none _ r (fun z hz => beq_ne _ _ (h z hz))

theorem usedP_false (r : List (Nat × Nat)) (i : Nat) (h : forall z, z ∈ r -> Not (z.1 = i)) : usedP r i = false :=
  anyL_none _ r (fun z hz => beq_ne _ _ (h z hz))

structure RFree (Pg Hl Pg' Hl' : List Nat) (r : List (Nat × Nat)) : Prop where
  mt : Mt Pg Hl r
  p1 : forall i, i ∈ Pg -> (forall z, z ∈ r -> Not (z.1 = i)) -> i ∈ Pg'
  h1 : forall j, j ∈ Hl -> (forall z, z ∈ r -> Not (z.2 = j)) -> j ∈ Hl'
  p2 : forall i, i ∈ Pg' -> i ∈ Pg /\ forall z, z ∈ r -> Not (z.1 = i)
  h2 : forall j, j ∈ Hl' -> j ∈ Hl /\ forall z, z ∈ r -> Not (z.2 = j)

def Inv (Pg' Hl' : List Nat) (r q p' : List (Nat × Nat)) : Prop :=
  (forall x, x ∈ q -> x ∈ r \/ x ∈ p') /\ (forall x, x ∈ p' -> x ∈ q) /\ (forall x, x ∈ p' -> x.1 ∈ Pg' /\ x.2 ∈ Hl')

def BrBack (r : List (Nat × Nat)) (t : MT) : Prop :=
  forall y, y ∈ brs (restr r t) -> Exists fun x => x ∈ brs t /\ x.2 = y.2 /\
    (forall z, z ∈ x.1 -> z ∈ r \/ z ∈ y.1) /\ (forall z, z ∈ y.1 -> z ∈ x.1)

def BrFwd (r : List (Nat × Nat)) (t : MT) : Prop :=
  forall x, x ∈ brs t -> Compat x.1 r -> Exists fun y => y ∈ brs (restr r t) /\ y.2 = x.2 /\ (forall z, z ∈ y.1 -> z ∈ x.1)

theorem uniq_of_wfp (Pg Hl : List Nat) (q : List (Nat × Nat)) (i : Nat) : forall ch : MTL, WFP Pg Hl q i ch -> Uniq ch
  | .nil, _ => True.intro
  | .cons _ _ rest, h => And.intro h.2.2.1 (uniq_of_wfp Pg Hl q i rest h.2.2.2.2)

theorem uniq_of_wfh (Pg Hl : List Nat) (q : List (Nat × Nat)) (j : Nat) : forall ch : MTL, WFH Pg Hl q j ch -> Uniq ch
  | .nil, _ => True.intro
  | .cons _ _ rest, h => And.intro h.2.2.1 (uniq_of_wfh Pg Hl q j rest h.2.2.2.2)

section
variable {Pg Hl Pg' Hl' : List Nat} {r : List (Nat × Nat)}

theorem wfp_restr (hF : RFree Pg Hl Pg' Hl' r) (i : Nat) (q p' : List (Nat × Nat)) (hpq : forall x, x ∈ p' -> x ∈ q) :
    forall ch : MTL, WFP Pg Hl q i ch ->
    (forall j t, InCh j t ch -> usedH r j = false -> WF Pg' Hl' ((i, j) :: p') (restr r t)) ->
    WFP Pg' Hl' p' i (restrLP r ch)
  | .nil, _, _ => True.intro
  | .cons j t rest, h, ih => by
    show WFP Pg' Hl' p' i (bsel (usedH r j) (restrLP r rest) (.cons j (restr r t) (restrLP r rest)))
    have ihr : forall j' t', InCh j' t' rest -> usedH r j' = false -> WF Pg' Hl' ((i, j') :: p') (restr r t') :=
      fun j' t' hin hu => ih j' t' (Or.inr hin) hu
    cases e : usedH r j with
    | true => exact wfp_restr hF i q p' hpq rest h.2.2.2.2 ihr
    | false =>
      refine And.intro (hF.h1 j h.1 (none_of_anyL Prod.snd j r e)) (And.intro (fun x hx => h.2.1 x (hpq x hx))
        (And.intro (fun t' hin => ?_) (And.intro (ih j t (Or.inl (And.intro rfl rfl)) e)
          (wfp_restr hF i q p' hpq rest h.2.2.2.2 ihr))))
      cases restrLP_inch r j t' rest hin with
      | intro u hu => exact h.2.2.1 u hu.1

theorem wfh_restr (hF : RFree Pg Hl Pg' Hl' r) (j : Nat) (q p' : List (Nat × Nat)) (hpq : forall x, x ∈ p' -> x ∈ q) :
    forall ch : MTL, WFH Pg Hl q j ch ->
    (forall i t, InCh i t ch -> usedP r i = false -> WF Pg' Hl' ((i, j) :: p') (restr r t)) ->
    WFH Pg' Hl' p' j (restrLH r ch)
  | .nil, _, _ => True.intro
  | .cons i t rest, h, ih => by
    show WFH Pg' Hl' p' j (bsel (usedP r i) (restrLH r rest) (.cons i (restr r t) (restrLH r rest)))
    have ihr : forall i' t', InCh i' t' rest -> usedP r i' = false -> WF Pg' Hl' ((i', j) :: p') (restr r t') :=
      fun i' t' hin hu => ih i' t' (Or.inr hin) hu
    cases e : usedP r i with
    | true => exact wfh_restr hF j q p' hpq rest h.2.2.2.2 ihr
    | false =>
      refine And.intro (hF.p1 i h.1 (none_of_anyL Prod.fst i r e)) (And.intro (fun x hx => h.2.1 x (hpq x hx))
        (And.intro (fun t' hin => ?_) (And.intro (ih i t (Or.inl (And.intro rfl rfl)) e)
          (wfh_restr hF j q p' hpq rest h.2.2.2.2 ihr))))
      cases restrLH_inch r i t' rest hin with
      | intro u hu => exact h.2.2.1 u hu.1

theorem inv_cons (q p' : List (Nat × Nat)) (hI : Inv Pg' Hl' r q p') (a : Nat × Nat) (ha : a.1 ∈ Pg' /\ a.2 ∈ Hl') :
    Inv Pg' Hl' r (a :: q) (a :: p') := by
  refine And.intro (fun x hx => ?_) (And.intro (fun x hx => ?_) (fun x hx => ?_))
  · cases mem_cons_cases hx with
    | inl e => exact Or.inr (by rw [e]; exact List.Mem.head p')
    | inr h2 =>
      cases hI.1 x h2 with
      | inl a1 => exact Or.inl a1
      | inr b1 => exact Or.inr (List.Mem.tail a b1)
  · cases mem_cons_cases hx with
    | inl e => rw [e]; exact List.Mem.head q
    | inr h2 => exact List.Mem.tail a (hI.2.1 x h2)
  · cases mem_cons_cases hx with
    | inl e => rw [e]; exact ha
    | inr h2 => exact hI.2.2 x h2

theorem inv_r (q p' : List (Nat × Nat)) (hI : Inv Pg' Hl' r q p') (a : Nat × Nat) (ha : a ∈ r) :
    Inv Pg' Hl' r (a :: q) p' := by
  refine And.intro (fun x hx => ?_) (And.intro (fun x hx => List.Mem.tail a (hI.2.1 x hx)) hI.2.2)
  cases mem_cons_cases hx with
  | inl e => rw [e]; exact Or.inl ha
  | inr h2 => exact hI.1 x h2

/-- The restriction theorem. -/
theorem restr_ok (hF : RFree Pg Hl Pg' Hl' r) : forall (t : MT) (q : List (Nat × Nat)), WF Pg Hl q t ->
    forall p', Inv Pg' Hl' r q p' -> WF Pg' Hl' p' (restr r t) /\ BrBack r t /\ BrFwd r t := by
  refine wf_ind Pg Hl (fun q t => forall p', Inv Pg' Hl' r q p' -> WF Pg' Hl' p' (restr r t) /\ BrBack r t /\ BrFwd r t)
    ?_ ?_ ?_
  · intro q b p' _
    refine And.intro True.intro (And.intro (fun y hy => ?_) (fun x hx _ => ?_))
    · exact Exists.intro y (And.intro hy (And.intro rfl (And.intro (fun z hz => Or.inr hz) (fun z hz => hz))))
    · exact Exists.intro x (And.intro hx (And.intro rfl (fun z hz => hz)))
  · intro q i ch h ih p' hI
    have unq : Uniq ch := uniq_of_wfp Pg Hl q i ch h.2.2.1
    cases el : lookP i r with
    | some j =>
      have hij : (i, j) ∈ r := lookP_some i r j el
      have hj : j ∈ Hl := (hF.mt.rng _ hij).2
      have un : forall x, x ∈ q -> Not (x.2 = j) := fun x hx ex => by
        cases hI.1 x hx with
        | inl xr => exact h.2.1 x hx ((hF.mt.cons x xr (i, j) hij).2 ex)
        | inr xp => exact (hF.h2 _ (hI.2.2 x xp).2).2 (i, j) hij ex.symm
      cases h.2.2.2 j hj un with
      | intro t0 ht0 =>
        have se : restrSel r j ch = restr r t0 := sel_eq r j t0 ch unq ht0
        have st : restr r (MT.qp i ch) = restr r t0 := by
          show optCase (lookP i r) (fun j => restrSel r j ch) (MT.qp i (restrLP r ch)) = restr r t0
          rw [el]; exact se
        have c := ih j t0 ht0 p' (inv_r q p' hI (i, j) hij)
        rw [st]
        refine And.intro c.1 (And.intro (fun y hy => ?_) (fun x hx hc => ?_))
        · cases c.2.1 y (by rw [st] at hy; exact hy) with
          | intro x0 hx0 =>
            refine Exists.intro ((i, j) :: x0.1, x0.2) (And.intro (brsP_of i j t0 x0 hx0.1 ch ht0)
              (And.intro hx0.2.1 (And.intro (fun z hz => ?_) (fun z hz => List.Mem.tail _ (hx0.2.2.2 z hz)))))
            cases mem_cons_cases hz with
            | inl e => rw [e]; exact Or.inl hij
            | inr h2 => exact hx0.2.2.1 z h2
        · cases mem_brsP i x ch hx with
          | intro j1 hj1 =>
            cases hj1 with
            | intro t1 ht1 =>
              cases ht1.2 with
              | intro x1 hx1 =>
                rw [hx1.2] at hc
                have cc := hc (i, j1) (List.Mem.head _) (i, j) hij
                have jj : j1 = j := cc.1 rfl
                rw [jj] at ht1
                have tt : t1 = t0 := inch_uniqP Pg Hl q i j t1 t0 ch h.2.2.1 ht1.1 ht0
                rw [tt] at hx1
                cases c.2.2 x1 hx1.1 (compat_mono _ _ _ _ hc (fun z hz => List.Mem.tail _ hz) (fun z hz => hz)) with
                | intro y hy =>
                  refine Exists.intro y (And.intro (by rw [st]; exact hy.1) (And.intro ?_ (fun z hz => ?_)))
                  · rw [hx1.2]; exact hy.2.1
                  · rw [hx1.2]; exact List.Mem.tail _ (hy.2.2 z hz)
    | none =>
      have nr := lookP_none i r el
      have iP : i ∈ Pg' := hF.p1 i h.1 nr
      have st : restr r (MT.qp i ch) = MT.qp i (restrLP r ch) := by
        show optCase (lookP i r) (fun j => restrSel r j ch) (MT.qp i (restrLP r ch)) = MT.qp i (restrLP r ch)
        rw [el]; rfl
      have ihc : forall j t, InCh j t ch -> usedH r j = false ->
          WF Pg' Hl' ((i, j) :: p') (restr r t) /\ BrBack r t /\ BrFwd r t := fun j t hin hu => by
        have jH := (Found.Pnp137.wfp_child Pg Hl q i j t ch h.2.2.1 hin).1
        exact ih j t hin ((i, j) :: p') (inv_cons q p' hI (i, j) (And.intro iP
          (hF.h1 j jH (none_of_anyL Prod.snd j r hu))))
      rw [st]
      refine And.intro ?_ (And.intro (fun y hy => ?_) (fun x hx hc => ?_))
      · refine And.intro iP (And.intro (fun x hx => h.2.1 x (hI.2.1 x hx))
          (And.intro (wfp_restr hF i q p' hI.2.1 ch h.2.2.1 (fun j t hin hu => (ihc j t hin hu).1)) (fun j hj hu => ?_)))
        have jH := hF.h2 j hj
        have unq2 : forall x, x ∈ q -> Not (x.2 = j) := fun x hx ex => by
          cases hI.1 x hx with
          | inl xr => exact jH.2 x xr ex
          | inr xp => exact hu x xp ex
        cases h.2.2.2 j jH.1 unq2 with
        | intro t ht => exact Exists.intro (restr r t) (inch_restrLP r j t (usedH_false r j jH.2) ch ht)
      · cases mem_brsP i y (restrLP r ch) (by rw [st] at hy; exact hy) with
        | intro j hj =>
          cases hj with
          | intro t' ht' =>
            cases ht'.2 with
            | intro y0 hy0 =>
              cases restrLP_inch r j t' ch ht'.1 with
              | intro t ht =>
                rw [ht.2.2] at hy0
                cases (ihc j t ht.1 ht.2.1).2.1 y0 hy0.1 with
                | intro x0 hx0 =>
                  refine Exists.intro ((i, j) :: x0.1, x0.2) (And.intro (brsP_of i j t x0 hx0.1 ch ht.1)
                    (And.intro ?_ (And.intro (fun z hz => ?_) (fun z hz => ?_))))
                  · rw [hy0.2]; exact hx0.2.1
                  · cases mem_cons_cases hz with
                    | inl e => rw [e, hy0.2]; exact Or.inr (List.Mem.head _)
                    | inr h2 =>
                      cases hx0.2.2.1 z h2 with
                      | inl a1 => exact Or.inl a1
                      | inr b1 => rw [hy0.2]; exact Or.inr (List.Mem.tail _ b1)
                  · rw [hy0.2] at hz
                    cases mem_cons_cases hz with
                    | inl e => rw [e]; exact List.Mem.head _
                    | inr h2 => exact List.Mem.tail _ (hx0.2.2.2 z h2)
      · cases mem_brsP i x ch hx with
        | intro j hj =>
          cases hj with
          | intro t ht =>
            cases ht.2 with
            | intro x0 hx0 =>
              rw [hx0.2] at hc
              have hu : usedH r j = false := usedH_false r j (fun z hz ez =>
                nr z hz (((hc (i, j) (List.Mem.head _) z hz).2 ez.symm).symm))
              cases (ihc j t ht.1 hu).2.2 x0 hx0.1 (compat_mono _ _ _ _ hc (fun z hz => List.Mem.tail _ hz) (fun z hz => hz)) with
              | intro y0 hy0 =>
                refine Exists.intro ((i, j) :: y0.1, y0.2)
                  (And.intro (by rw [st]; exact brsP_of i j (restr r t) y0 hy0.1 (restrLP r ch) (inch_restrLP r j t hu ch ht.1))
                    (And.intro ?_ (fun z hz => ?_)))
                · rw [hx0.2]; exact hy0.2.1
                · rw [hx0.2]
                  cases mem_cons_cases hz with
                  | inl e => rw [e]; exact List.Mem.head _
                  | inr h2 => exact List.Mem.tail _ (hy0.2.2 z h2)
  · intro q j ch h ih p' hI
    have unq : Uniq ch := uniq_of_wfh Pg Hl q j ch h.2.2.1
    cases el : lookH j r with
    | some i =>
      have hij : (i, j) ∈ r := lookH_some j r i el
      have hi : i ∈ Pg := (hF.mt.rng _ hij).1
      have un : forall x, x ∈ q -> Not (x.1 = i) := fun x hx ex => by
        cases hI.1 x hx with
        | inl xr => exact h.2.1 x hx ((hF.mt.cons x xr (i, j) hij).1 ex)
        | inr xp => exact (hF.p2 _ (hI.2.2 x xp).1).2 (i, j) hij ex.symm
      cases h.2.2.2 i hi un with
      | intro t0 ht0 =>
        have se : restrSel r i ch = restr r t0 := sel_eq r i t0 ch unq ht0
        have st : restr r (MT.qh j ch) = restr r t0 := by
          show optCase (lookH j r) (fun i => restrSel r i ch) (MT.qh j (restrLH r ch)) = restr r t0
          rw [el]; exact se
        have c := ih i t0 ht0 p' (inv_r q p' hI (i, j) hij)
        rw [st]
        refine And.intro c.1 (And.intro (fun y hy => ?_) (fun x hx hc => ?_))
        · cases c.2.1 y (by rw [st] at hy; exact hy) with
          | intro x0 hx0 =>
            refine Exists.intro ((i, j) :: x0.1, x0.2) (And.intro (brsH_of i j t0 x0 hx0.1 ch ht0)
              (And.intro hx0.2.1 (And.intro (fun z hz => ?_) (fun z hz => List.Mem.tail _ (hx0.2.2.2 z hz)))))
            cases mem_cons_cases hz with
            | inl e => rw [e]; exact Or.inl hij
            | inr h2 => exact hx0.2.2.1 z h2
        · cases mem_brsH j x ch hx with
          | intro i1 hi1 =>
            cases hi1 with
            | intro t1 ht1 =>
              cases ht1.2 with
              | intro x1 hx1 =>
                rw [hx1.2] at hc
                have cc := hc (i1, j) (List.Mem.head _) (i, j) hij
                have ii : i1 = i := cc.2 rfl
                rw [ii] at ht1
                have tt : t1 = t0 := inch_uniqH Pg Hl q i j t1 t0 ch h.2.2.1 ht1.1 ht0
                rw [tt] at hx1
                cases c.2.2 x1 hx1.1 (compat_mono _ _ _ _ hc (fun z hz => List.Mem.tail _ hz) (fun z hz => hz)) with
                | intro y hy =>
                  refine Exists.intro y (And.intro (by rw [st]; exact hy.1) (And.intro ?_ (fun z hz => ?_)))
                  · rw [hx1.2]; exact hy.2.1
                  · rw [hx1.2]; exact List.Mem.tail _ (hy.2.2 z hz)
    | none =>
      have nr := lookH_none j r el
      have jH : j ∈ Hl' := hF.h1 j h.1 nr
      have st : restr r (MT.qh j ch) = MT.qh j (restrLH r ch) := by
        show optCase (lookH j r) (fun i => restrSel r i ch) (MT.qh j (restrLH r ch)) = MT.qh j (restrLH r ch)
        rw [el]; rfl
      have ihc : forall i t, InCh i t ch -> usedP r i = false ->
          WF Pg' Hl' ((i, j) :: p') (restr r t) /\ BrBack r t /\ BrFwd r t := fun i t hin hu => by
        have iP := (Found.Pnp137.wfh_child Pg Hl q i j t ch h.2.2.1 hin).1
        exact ih i t hin ((i, j) :: p') (inv_cons q p' hI (i, j) (And.intro
          (hF.p1 i iP (none_of_anyL Prod.fst i r hu)) jH))
      rw [st]
      refine And.intro ?_ (And.intro (fun y hy => ?_) (fun x hx hc => ?_))
      · refine And.intro jH (And.intro (fun x hx => h.2.1 x (hI.2.1 x hx))
          (And.intro (wfh_restr hF j q p' hI.2.1 ch h.2.2.1 (fun i t hin hu => (ihc i t hin hu).1)) (fun i hi hu => ?_)))
        have iP := hF.p2 i hi
        have unq2 : forall x, x ∈ q -> Not (x.1 = i) := fun x hx ex => by
          cases hI.1 x hx with
          | inl xr => exact iP.2 x xr ex
          | inr xp => exact hu x xp ex
        cases h.2.2.2 i iP.1 unq2 with
        | intro t ht => exact Exists.intro (restr r t) (inch_restrLH r i t (usedP_false r i iP.2) ch ht)
      · cases mem_brsH j y (restrLH r ch) (by rw [st] at hy; exact hy) with
        | intro i hi =>
          cases hi with
          | intro t' ht' =>
            cases ht'.2 with
            | intro y0 hy0 =>
              cases restrLH_inch r i t' ch ht'.1 with
              | intro t ht =>
                rw [ht.2.2] at hy0
                cases (ihc i t ht.1 ht.2.1).2.1 y0 hy0.1 with
                | intro x0 hx0 =>
                  refine Exists.intro ((i, j) :: x0.1, x0.2) (And.intro (brsH_of i j t x0 hx0.1 ch ht.1)
                    (And.intro ?_ (And.intro (fun z hz => ?_) (fun z hz => ?_))))
                  · rw [hy0.2]; exact hx0.2.1
                  · cases mem_cons_cases hz with
                    | inl e => rw [e, hy0.2]; exact Or.inr (List.Mem.head _)
                    | inr h2 =>
                      cases hx0.2.2.1 z h2 with
                      | inl a1 => exact Or.inl a1
                      | inr b1 => rw [hy0.2]; exact Or.inr (List.Mem.tail _ b1)
                  · rw [hy0.2] at hz
                    cases mem_cons_cases hz with
                    | inl e => rw [e]; exact List.Mem.head _
                    | inr h2 => exact List.Mem.tail _ (hx0.2.2.2 z h2)
      · cases mem_brsH j x ch hx with
        | intro i hi =>
          cases hi with
          | intro t ht =>
            cases ht.2 with
            | intro x0 hx0 =>
              rw [hx0.2] at hc
              have hu : usedP r i = false := usedP_false r i (fun z hz ez =>
                nr z hz (((hc (i, j) (List.Mem.head _) z hz).1 ez.symm).symm))
              cases (ihc i t ht.1 hu).2.2 x0 hx0.1 (compat_mono _ _ _ _ hc (fun z hz => List.Mem.tail _ hz) (fun z hz => hz)) with
              | intro y0 hy0 =>
                refine Exists.intro ((i, j) :: y0.1, y0.2)
                  (And.intro (by rw [st]; exact brsH_of i j (restr r t) y0 hy0.1 (restrLH r ch) (inch_restrLH r i t hu ch ht.1))
                    (And.intro ?_ (fun z hz => ?_)))
                · rw [hx0.2]; exact hy0.2.1
                · rw [hx0.2]
                  cases mem_cons_cases hz with
                  | inl e => rw [e]; exact List.Mem.head _
                  | inr h2 => exact List.Mem.tail _ (hy0.2.2 z h2)

end

end Found.Pnp140

#print axioms Found.Pnp140.anyL_none
#print axioms Found.Pnp140.beq_ne
#print axioms Found.Pnp140.usedH_false
#print axioms Found.Pnp140.usedP_false
#print axioms Found.Pnp140.uniq_of_wfp
#print axioms Found.Pnp140.uniq_of_wfh
#print axioms Found.Pnp140.wfp_restr
#print axioms Found.Pnp140.wfh_restr
#print axioms Found.Pnp140.inv_cons
#print axioms Found.Pnp140.inv_r
#print axioms Found.Pnp140.restr_ok
