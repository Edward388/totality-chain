/-
  T330 piece 138. found/Pnp138 -- every small matching follows some branch of a well-formed
  matching decision tree (proof complexity ladder, step 3: bounded-depth Frege).

  Let Pg and Hl be duplicate-free with |Hl| <= |Pg|, t well formed below the path p, and pi a
  matching compatible with p with |pi| + (|p| + height t) <= |Hl|. At a pigeon query i, if pi
  places i then its hole is an answer, otherwise a hole used neither by pi nor by p is an
  answer (free_hole); at a hole query symmetrically with pigeons. So some branch of t is
  compatible with pi (br_comp; at the root: tree_comp).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp137

namespace Found.Pnp138

open Found.Pnp115 (anyL mem_cons_cases beq_eq)
open Found.Pnp116 (anyL_ex mem_app mem_app_l mem_app_r len_app)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp123 (Dist)
open Found.Pnp124 (len_mapL)
open Found.Pnp133 (Cons Compat Mt compat_symm compat_app free_hole)
open Found.Pnp135 (none_of_anyL)
open Found.Pnp136 (MT MTL brs ht htL InCh inch_ht brsP_of brsH_of)
open Found.Pnp137 (WF wf_ind)

theorem len_child (a b c d n : Nat) (hc : c <= d) (h : a + (b + (d + 1)) <= n) : a + ((b + 1) + c) <= n :=
  Nat.le_trans (Nat.le_trans (Nat.le_of_eq (congrArg (a + ·) (Nat.succ_add b c)))
    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.add_le_add_left hc b)) a)) h

theorem len_free (a b d n : Nat) (h : a + (b + (d + 1)) <= n) : a + b < n :=
  Nat.lt_of_lt_of_le (Nat.succ_le_succ (Nat.add_le_add_left (Nat.le_add_right b d) a)) h

/-- A matching that places pigeon q.1 in hole q.2 is compatible with the pair (q.1, q.2). -/
theorem compat_q (Pg Hl : List Nat) (r : List (Nat × Nat)) (hr : Mt Pg Hl r) (q : Nat × Nat) (hq : q ∈ r)
    (i j : Nat) (hi : q.1 = i) (hj : q.2 = j) : Compat r [(i, j)] := fun a ha x hx => by
  cases mem_cons_cases hx with
  | inr h2 => exact nomatch h2
  | inl ex =>
    rw [ex]
    have c := hr.cons a ha q hq
    exact And.intro (fun e => (c.1 (e.trans hi.symm)).trans hj) (fun e => (c.2 (e.trans hj.symm)).trans hi)

theorem compat_cons_r (r : List (Nat × Nat)) (a : Nat × Nat) (p : List (Nat × Nat)) (h1 : Compat r [a])
    (h2 : Compat r p) : Compat r (a :: p) := fun x hx y hy => by
  cases mem_cons_cases hy with
  | inl e => rw [e]; exact h1 x hx a (List.Mem.head [])
  | inr h3 => exact h2 x hx y h3

theorem br_comp (Pg Hl : List Nat) (dP : Dist Pg) (dH : Dist Hl) (hsz : Hl.length <= Pg.length) :
    forall (t : MT) (p : List (Nat × Nat)), WF Pg Hl p t ->
    forall r, Mt Pg Hl r -> Compat r p -> r.length + (p.length + ht t) <= Hl.length ->
    Exists fun x => x ∈ brs t /\ Compat x.1 r := by
  refine wf_ind Pg Hl (fun p t => forall r, Mt Pg Hl r -> Compat r p -> r.length + (p.length + ht t) <= Hl.length ->
    Exists fun x => x ∈ brs t /\ Compat x.1 r) ?_ ?_ ?_
  · intro p b r _ _ _
    exact Exists.intro ([], b) (And.intro (List.Mem.head []) (fun _ hx _ _ => nomatch hx))
  · intro p i ch h ih r hr hc hl
    have finish : forall j t0, InCh j t0 ch -> Compat r [(i, j)] ->
        Exists fun x => x ∈ brs (MT.qp i ch) /\ Compat x.1 r := by
      intro j t0 hin cj
      cases ih j t0 hin r hr (compat_cons_r r (i, j) p cj hc)
          (len_child _ _ _ _ _ (inch_ht j t0 ch hin) hl) with
      | intro x0 hx0 =>
        exact Exists.intro ((i, j) :: x0.1, x0.2) (And.intro (brsP_of i j t0 x0 hx0.1 ch hin)
          (compat_app [(i, j)] x0.1 r (compat_symm _ _ cj) hx0.2))
    cases e : anyL (fun q : Nat × Nat => Nat.beq q.1 i) r with
    | true =>
      cases anyL_ex _ r e with
      | intro q hq =>
        have qi : q.1 = i := beq_eq _ _ hq.2
        have hj0 := (hr.rng q hq.1).2
        have un : forall z, z ∈ p -> Not (z.2 = q.2) := fun z hz ez =>
          h.2.1 z hz ((((hc q hq.1 z hz).2 ez.symm)).symm.trans qi)
        cases h.2.2.2 q.2 hj0 un with
        | intro t0 ht0 => exact finish q.2 t0 ht0 (compat_q Pg Hl r hr q hq.1 i q.2 qi rfl)
    | false =>
      have ni := none_of_anyL Prod.fst i r e
      have ll : (mapL Prod.snd r ++ mapL Prod.snd p).length < Hl.length := by
        rw [len_app, len_mapL, len_mapL]; exact len_free _ _ _ _ hl
      cases free_hole Hl _ dH ll with
      | intro j hj =>
        have un : forall z, z ∈ p -> Not (z.2 = j) := fun z hz ez =>
          hj.2 (mem_app_r _ _ _ (ez ▸ mem_mapL Prod.snd z p hz))
        cases h.2.2.2 j hj.1 un with
        | intro t0 ht0 =>
          refine finish j t0 ht0 (fun a ha x hx => ?_)
          cases mem_cons_cases hx with
          | inr h2 => exact nomatch h2
          | inl ex =>
            rw [ex]
            refine And.intro (fun c => absurd c (ni a ha)) (fun c => ?_)
            have t := mem_mapL Prod.snd a r ha
            rw [c] at t
            exact False.elim (hj.2 (mem_app_l _ _ _ t))
  · intro p j ch h ih r hr hc hl
    have finish : forall i t0, InCh i t0 ch -> Compat r [(i, j)] ->
        Exists fun x => x ∈ brs (MT.qh j ch) /\ Compat x.1 r := by
      intro i t0 hin ci
      cases ih i t0 hin r hr (compat_cons_r r (i, j) p ci hc)
          (len_child _ _ _ _ _ (inch_ht i t0 ch hin) hl) with
      | intro x0 hx0 =>
        exact Exists.intro ((i, j) :: x0.1, x0.2) (And.intro (brsH_of i j t0 x0 hx0.1 ch hin)
          (compat_app [(i, j)] x0.1 r (compat_symm _ _ ci) hx0.2))
    cases e : anyL (fun q : Nat × Nat => Nat.beq q.2 j) r with
    | true =>
      cases anyL_ex _ r e with
      | intro q hq =>
        have qj : q.2 = j := beq_eq _ _ hq.2
        have hi0 := (hr.rng q hq.1).1
        have un : forall z, z ∈ p -> Not (z.1 = q.1) := fun z hz ez =>
          h.2.1 z hz ((((hc q hq.1 z hz).1 ez.symm)).symm.trans qj)
        cases h.2.2.2 q.1 hi0 un with
        | intro t0 ht0 => exact finish q.1 t0 ht0 (compat_q Pg Hl r hr q hq.1 q.1 j rfl qj)
    | false =>
      have nj := none_of_anyL Prod.snd j r e
      have ll : (mapL Prod.fst r ++ mapL Prod.fst p).length < Pg.length := by
        rw [len_app, len_mapL, len_mapL]; exact Nat.lt_of_lt_of_le (len_free _ _ _ _ hl) hsz
      cases free_hole Pg _ dP ll with
      | intro i hi =>
        have un : forall z, z ∈ p -> Not (z.1 = i) := fun z hz ez =>
          hi.2 (mem_app_r _ _ _ (ez ▸ mem_mapL Prod.fst z p hz))
        cases h.2.2.2 i hi.1 un with
        | intro t0 ht0 =>
          refine finish i t0 ht0 (fun a ha x hx => ?_)
          cases mem_cons_cases hx with
          | inr h2 => exact nomatch h2
          | inl ex =>
            rw [ex]
            refine And.intro (fun c => ?_) (fun c => absurd c (nj a ha))
            have t := mem_mapL Prod.fst a r ha
            rw [c] at t
            exact False.elim (hi.2 (mem_app_l _ _ _ t))

/-- At the root: a matching r with |r| + height t <= |Hl| follows some branch. -/
theorem tree_comp (Pg Hl : List Nat) (dP : Dist Pg) (dH : Dist Hl) (hsz : Hl.length <= Pg.length)
    (t : MT) (ht0 : WF Pg Hl [] t) (r : List (Nat × Nat)) (hr : Mt Pg Hl r) (hl : r.length + ht t <= Hl.length) :
    Exists fun x => x ∈ brs t /\ Compat x.1 r :=
  br_comp Pg Hl dP dH hsz t [] ht0 r hr (fun _ _ _ hy => nomatch hy)
    (Nat.le_trans (Nat.le_of_eq (congrArg (r.length + ·) (Nat.zero_add (ht t)))) hl)

end Found.Pnp138

#print axioms Found.Pnp138.len_child
#print axioms Found.Pnp138.len_free
#print axioms Found.Pnp138.compat_q
#print axioms Found.Pnp138.compat_cons_r
#print axioms Found.Pnp138.br_comp
#print axioms Found.Pnp138.tree_comp
