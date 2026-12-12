/-
  T330 piece 160. found/Pnp160 -- the height of a canonical tree is bounded by its longest
  branch (proof complexity ladder, step 3: bounded-depth Frege, the layer induction).

  Universe Pg, Hl (distinct, |Hl| <= |Pg|), terms tau inside the universe with Compat tau tau
  and |vtx tau| <= c. Then:
    * qv_nbc, ct_nb: below a path consistent with the current term (answers following the term),
      and below every node of ct, there is a branch;
    * qv_nbl: below a query node of qv with |p| + |vs| <= |Hl| there is a branch (free holes and
      pigeons exist);
    * qv_ht, ct_ht: if every branch of ct G p has length at most K and |p| + K + c <= |Hl|, then
      ht (ct G p) <= K.
  So a canonical tree whose branches are short has small height (needed for KComp).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp159

namespace Found.Pnp160

open Found.Pnp115 (anyL anyL_true beq_eq beq_self)
open Found.Pnp116 (anyL_ex)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp123 (Dist)
open Found.Pnp124 (len_mapL)
open Found.Pnp133 (Cons Compat free_hole)
open Found.Pnp136 (MT MTL brs ht htL mx_lub brsP_of brsH_of)
open Found.Pnp139 (bsel usedP usedH)
open Found.Pnp141 (filt filt_mem mkCh inch_mkCh vtx frH frP qv ct consB mem_vtx_p mem_vtx_h)
open Found.Pnp149 (consB_true)

theorem free_h (Hl : List Nat) (p : List (Nat × Nat)) (dH : Dist Hl) (hl : p.length < Hl.length) :
    Exists fun j => j ∈ frH Hl p := by
  have ⟨j, hj⟩ := free_hole Hl (mapL (fun x : Nat × Nat => x.2) p) dH (by rw [len_mapL]; exact hl)
  have u : usedH p j = false := by
    cases e : usedH p j with
    | false => rfl
    | true =>
      have ⟨x, hx⟩ := anyL_ex _ p e
      have q : x.2 = j := beq_eq _ _ hx.2
      exact absurd (q ▸ mem_mapL (fun x : Nat × Nat => x.2) x p hx.1) hj.2
  exact Exists.intro j (filt_mem _ j (by show (!(usedH p j)) = true; rw [u]; rfl) Hl hj.1)

theorem free_p (Pg : List Nat) (p : List (Nat × Nat)) (dP : Dist Pg) (hl : p.length < Pg.length) :
    Exists fun i => i ∈ frP Pg p := by
  have ⟨i, hi⟩ := free_hole Pg (mapL (fun x : Nat × Nat => x.1) p) dP (by rw [len_mapL]; exact hl)
  have u : usedP p i = false := by
    cases e : usedP p i with
    | false => rfl
    | true =>
      have ⟨x, hx⟩ := anyL_ex _ p e
      have q : x.1 = i := beq_eq _ _ hx.2
      exact absurd (q ▸ mem_mapL (fun x : Nat × Nat => x.1) x p hx.1) hi.2
  exact Exists.intro i (filt_mem _ i (by show (!(usedP p i)) = true; rw [u]; rfl) Pg hi.1)

theorem htL_mk (f : Nat -> MT) (K : Nat) : forall l : List Nat, (forall j, j ∈ l -> ht (f j) <= K) -> htL (mkCh f l) <= K
  | [], _ => Nat.zero_le K
  | a :: l, h => mx_lub _ _ K (h a (List.Mem.head l)) (htL_mk f K l (fun j hj => h j (List.Mem.tail a hj)))

theorem ar1 (a K : Nat) (c : Nat) : (a + 1) + K + c = a + (K + 1) + c := by
  rw [Nat.succ_add]
  try rfl

theorem ar2 (a b : Nat) : (a + 1) + b = a + (b + 1) := by
  rw [Nat.succ_add]
  try rfl

theorem lt_of_room (a K c v M : Nat) (h : a + K + c <= M) (hv : v + 1 <= c) : a < M :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_left 1 v) hv) a)
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right a K) c) h))

theorem room_child (a K c v M : Nat) (h : a + K + c <= M) (hv : v + 1 <= c) : (a + 1) + v <= M :=
  Nat.le_trans (Nat.le_of_eq (ar2 a v)) (Nat.le_trans (Nat.add_le_add_left hv a)
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right a K) c) h))

section
variable (Pg Hl : List Nat)

/-- Following the term: a branch below every node consistent with the current term. -/
theorem qv_nbc (k : List (Nat × Nat) -> MT) (hk : forall p', Exists fun x => x ∈ brs (k p'))
    (tau : List (Nat × Nat)) (hT : Compat tau tau) (hU : forall a, a ∈ tau -> a.1 ∈ Pg /\ a.2 ∈ Hl) :
    forall (vs : List (Bool × Nat)) (p : List (Nat × Nat)), (forall a, a ∈ tau -> forall b, b ∈ p -> Cons a b) ->
    (forall v, v ∈ vs -> v ∈ vtx tau) -> Exists fun x => x ∈ brs (qv Pg Hl k tau vs p)
  | [], p, _, _ => by
    show Exists fun x => x ∈ brs (bsel (Found.Pnp141.subB tau p) (MT.leaf true) (k p))
    cases Found.Pnp141.subB tau p with
    | true => exact Exists.intro ([], true) (List.Mem.head _)
    | false => exact hk p
  | (true, i) :: vs, p, hc, hv => by
    show Exists fun x => x ∈ brs (bsel (usedP p i) (qv Pg Hl k tau vs p)
      (.qp i (mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) (frH Hl p))))
    cases e : usedP p i with
    | true => exact qv_nbc k hk tau hT hU vs p hc (fun v hv' => hv v (List.Mem.tail _ hv'))
    | false =>
      have ⟨a, ha⟩ := mem_vtx_p tau i (hv (true, i) (List.Mem.head _))
      have fj : usedH p a.2 = false := by
        cases e2 : usedH p a.2 with
        | false => rfl
        | true =>
          have ⟨q, hq⟩ := anyL_ex _ p e2
          have q2 : q.2 = a.2 := beq_eq _ _ hq.2
          have q1 : q.1 = i := ((hc a ha.1 q hq.1).2 q2.symm).symm.trans ha.2
          have t : usedP p i = true := anyL_true (fun x : Nat × Nat => Nat.beq x.1 i) q (by rw [q1]; exact beq_self i) p hq.1
          rw [e] at t
          exact Bool.noConfusion t
      have hjF : a.2 ∈ frH Hl p := filt_mem _ a.2 (by show (!(usedH p a.2)) = true; rw [fj]; rfl) Hl (hU a ha.1).2
      have ea : (i, a.2) = a := by rw [<- ha.2]
      have hc' : forall a', a' ∈ tau -> forall b, b ∈ (i, a.2) :: p -> Cons a' b := fun a' ha' b hb => by
        cases hb with
        | head => rw [ea]; exact hT a' ha' a ha.1
        | tail _ h2 => exact hc a' ha' b h2
      have ⟨y, hy⟩ := qv_nbc k hk tau hT hU vs ((i, a.2) :: p) hc' (fun v hv' => hv v (List.Mem.tail _ hv'))
      exact Exists.intro _ (brsP_of i a.2 _ y hy _ (inch_mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) a.2 (frH Hl p) hjF))
  | (false, j) :: vs, p, hc, hv => by
    show Exists fun x => x ∈ brs (bsel (usedH p j) (qv Pg Hl k tau vs p)
      (.qh j (mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) (frP Pg p))))
    cases e : usedH p j with
    | true => exact qv_nbc k hk tau hT hU vs p hc (fun v hv' => hv v (List.Mem.tail _ hv'))
    | false =>
      have ⟨a, ha⟩ := mem_vtx_h tau j (hv (false, j) (List.Mem.head _))
      have fi : usedP p a.1 = false := by
        cases e2 : usedP p a.1 with
        | false => rfl
        | true =>
          have ⟨q, hq⟩ := anyL_ex _ p e2
          have q1 : q.1 = a.1 := beq_eq _ _ hq.2
          have q2 : q.2 = j := ((hc a ha.1 q hq.1).1 q1.symm).symm.trans ha.2
          have t : usedH p j = true := anyL_true (fun x : Nat × Nat => Nat.beq x.2 j) q (by rw [q2]; exact beq_self j) p hq.1
          rw [e] at t
          exact Bool.noConfusion t
      have hiF : a.1 ∈ frP Pg p := filt_mem _ a.1 (by show (!(usedP p a.1)) = true; rw [fi]; rfl) Pg (hU a ha.1).1
      have ea : (a.1, j) = a := by rw [<- ha.2]
      have hc' : forall a', a' ∈ tau -> forall b, b ∈ (a.1, j) :: p -> Cons a' b := fun a' ha' b hb => by
        cases hb with
        | head => rw [ea]; exact hT a' ha' a ha.1
        | tail _ h2 => exact hc a' ha' b h2
      have ⟨y, hy⟩ := qv_nbc k hk tau hT hU vs ((a.1, j) :: p) hc' (fun v hv' => hv v (List.Mem.tail _ hv'))
      exact Exists.intro _ (brsH_of a.1 j _ y hy _ (inch_mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) a.1 (frP Pg p) hiF))

/-- Every node of a canonical tree has a branch below it. -/
theorem ct_nb : forall (G : List (List (Nat × Nat))),
    (forall tau, tau ∈ G -> Compat tau tau /\ forall a, a ∈ tau -> a.1 ∈ Pg /\ a.2 ∈ Hl) ->
    forall p, Exists fun x => x ∈ brs (ct Pg Hl G p)
  | [], _, _ => Exists.intro ([], false) (List.Mem.head _)
  | tau :: G, hG, p => by
    show Exists fun x => x ∈ brs (bsel (consB p tau) (qv Pg Hl (fun p' => ct Pg Hl G p') tau (vtx tau) p) (ct Pg Hl G p))
    have hG' : forall t, t ∈ G -> Compat t t /\ forall a, a ∈ t -> a.1 ∈ Pg /\ a.2 ∈ Hl :=
      fun t ht => hG t (List.Mem.tail _ ht)
    cases e : consB p tau with
    | true =>
      exact qv_nbc Pg Hl (fun p' => ct Pg Hl G p') (ct_nb G hG') tau (hG tau (List.Mem.head _)).1
        (hG tau (List.Mem.head _)).2 (vtx tau) p (consB_true p tau e) (fun v hv => hv)
    | false => exact ct_nb G hG' p

/-- Below a query node with room for the remaining queries there is a branch. -/
theorem qv_nbl (dP : Dist Pg) (dH : Dist Hl) (hsz : Hl.length <= Pg.length) (k : List (Nat × Nat) -> MT) (hk : forall p', Exists fun x => x ∈ brs (k p'))
    (tau : List (Nat × Nat)) :
    forall (vs : List (Bool × Nat)) (p : List (Nat × Nat)), p.length + vs.length <= Hl.length ->
    Exists fun x => x ∈ brs (qv Pg Hl k tau vs p)
  | [], p, _ => by
    show Exists fun x => x ∈ brs (bsel (Found.Pnp141.subB tau p) (MT.leaf true) (k p))
    cases Found.Pnp141.subB tau p with
    | true => exact Exists.intro ([], true) (List.Mem.head _)
    | false => exact hk p
  | (true, i) :: vs, p, hl => by
    show Exists fun x => x ∈ brs (bsel (usedP p i) (qv Pg Hl k tau vs p)
      (.qp i (mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) (frH Hl p))))
    cases usedP p i with
    | true => exact qv_nbl dP dH hsz k hk tau vs p (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) hl)
    | false =>
      have ⟨j, hj⟩ := free_h Hl p dH (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) hl)
      have ⟨y, hy⟩ := qv_nbl dP dH hsz k hk tau vs ((i, j) :: p) (Nat.le_trans (Nat.le_of_eq (ar2 p.length vs.length)) hl)
      exact Exists.intro _ (brsP_of i j _ y hy _ (inch_mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) j (frH Hl p) hj))
  | (false, j) :: vs, p, hl => by
    show Exists fun x => x ∈ brs (bsel (usedH p j) (qv Pg Hl k tau vs p)
      (.qh j (mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) (frP Pg p))))
    cases usedH p j with
    | true => exact qv_nbl dP dH hsz k hk tau vs p (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) hl)
    | false =>
      have ⟨i, hi⟩ := free_p Pg p dP (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) hl) hsz)
      have ⟨y, hy⟩ := qv_nbl dP dH hsz k hk tau vs ((i, j) :: p) (Nat.le_trans (Nat.le_of_eq (ar2 p.length vs.length)) hl)
      exact Exists.intro _ (brsH_of i j _ y hy _ (inch_mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) i (frP Pg p) hi))

/-- Heights of qv nodes. -/
theorem qv_ht (dP : Dist Pg) (dH : Dist Hl) (hsz : Hl.length <= Pg.length) (c : Nat) (k : List (Nat × Nat) -> MT) (hkn : forall p', Exists fun x => x ∈ brs (k p'))
    (hkh : forall p' K, p'.length + K + c <= Hl.length -> (forall x, x ∈ brs (k p') -> x.1.length <= K) -> ht (k p') <= K)
    (tau : List (Nat × Nat)) :
    forall (vs : List (Bool × Nat)) (p : List (Nat × Nat)) (K : Nat), vs.length <= c ->
    p.length + K + c <= Hl.length -> (forall x, x ∈ brs (qv Pg Hl k tau vs p) -> x.1.length <= K) ->
    ht (qv Pg Hl k tau vs p) <= K
  | [], p, K, _, h, hb => by
    have hb' : forall x, x ∈ brs (bsel (Found.Pnp141.subB tau p) (MT.leaf true) (k p)) -> x.1.length <= K := hb
    show ht (bsel (Found.Pnp141.subB tau p) (MT.leaf true) (k p)) <= K
    cases e : Found.Pnp141.subB tau p with
    | true => exact Nat.zero_le K
    | false => rw [e] at hb'; exact hkh p K h hb'
  | (true, i) :: vs, p, K, hv, h, hb => by
    have hb' : forall x, x ∈ brs (bsel (usedP p i) (qv Pg Hl k tau vs p)
        (.qp i (mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) (frH Hl p)))) -> x.1.length <= K := hb
    show ht (bsel (usedP p i) (qv Pg Hl k tau vs p) (.qp i (mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) (frH Hl p)))) <= K
    cases e : usedP p i with
    | true =>
      rw [e] at hb'
      exact qv_ht dP dH hsz c k hkn hkh tau vs p K (Nat.le_of_succ_le hv) h hb'
    | false =>
      rw [e] at hb'
      have ⟨j, hj⟩ := free_h Hl p dH (lt_of_room p.length K c vs.length Hl.length h hv)
      have ⟨y, hy⟩ := qv_nbl Pg Hl dP dH hsz k hkn tau vs ((i, j) :: p) (room_child p.length K c vs.length Hl.length h hv)
      have hb0 := hb' _ (brsP_of i j _ y hy _ (inch_mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) j (frH Hl p) hj))
      cases K with
      | zero => exact absurd hb0 (Nat.not_succ_le_zero _)
      | succ K' =>
        show htL (mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) (frH Hl p)) + 1 <= K' + 1
        refine Nat.succ_le_succ (htL_mk _ K' _ (fun j' hj' => ?_))
        refine qv_ht dP dH hsz c k hkn hkh tau vs ((i, j') :: p) K' (Nat.le_of_succ_le hv)
          (Nat.le_trans (Nat.le_of_eq (ar1 p.length K' c)) h) (fun z hz => ?_)
        exact Nat.le_of_succ_le_succ (hb' _ (brsP_of i j' _ z hz _
          (inch_mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: p)) j' (frH Hl p) hj')))
  | (false, j) :: vs, p, K, hv, h, hb => by
    have hb' : forall x, x ∈ brs (bsel (usedH p j) (qv Pg Hl k tau vs p)
        (.qh j (mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) (frP Pg p)))) -> x.1.length <= K := hb
    show ht (bsel (usedH p j) (qv Pg Hl k tau vs p) (.qh j (mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) (frP Pg p)))) <= K
    cases e : usedH p j with
    | true =>
      rw [e] at hb'
      exact qv_ht dP dH hsz c k hkn hkh tau vs p K (Nat.le_of_succ_le hv) h hb'
    | false =>
      rw [e] at hb'
      have ⟨i, hi⟩ := free_p Pg p dP (Nat.lt_of_lt_of_le (lt_of_room p.length K c vs.length Hl.length h hv) hsz)
      have ⟨y, hy⟩ := qv_nbl Pg Hl dP dH hsz k hkn tau vs ((i, j) :: p) (room_child p.length K c vs.length Hl.length h hv)
      have hb0 := hb' _ (brsH_of i j _ y hy _ (inch_mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) i (frP Pg p) hi))
      cases K with
      | zero => exact absurd hb0 (Nat.not_succ_le_zero _)
      | succ K' =>
        show htL (mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) (frP Pg p)) + 1 <= K' + 1
        refine Nat.succ_le_succ (htL_mk _ K' _ (fun i' hi' => ?_))
        refine qv_ht dP dH hsz c k hkn hkh tau vs ((i', j) :: p) K' (Nat.le_of_succ_le hv)
          (Nat.le_trans (Nat.le_of_eq (ar1 p.length K' c)) h) (fun z hz => ?_)
        exact Nat.le_of_succ_le_succ (hb' _ (brsH_of i' j _ z hz _
          (inch_mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: p)) i' (frP Pg p) hi')))

/-- The height of a canonical tree is at most its longest branch, given room. -/
theorem ct_ht (dP : Dist Pg) (dH : Dist Hl) (hsz : Hl.length <= Pg.length) (c : Nat) : forall (G : List (List (Nat × Nat))),
    (forall tau, tau ∈ G -> Compat tau tau /\ (forall a, a ∈ tau -> a.1 ∈ Pg /\ a.2 ∈ Hl) /\ (vtx tau).length <= c) ->
    forall p K, p.length + K + c <= Hl.length -> (forall x, x ∈ brs (ct Pg Hl G p) -> x.1.length <= K) ->
    ht (ct Pg Hl G p) <= K
  | [], _, _, K, _, _ => Nat.zero_le K
  | tau :: G, hG, p, K, h, hb => by
    have hb' : forall x, x ∈ brs (bsel (consB p tau) (qv Pg Hl (fun p' => ct Pg Hl G p') tau (vtx tau) p)
        (ct Pg Hl G p)) -> x.1.length <= K := hb
    show ht (bsel (consB p tau) (qv Pg Hl (fun p' => ct Pg Hl G p') tau (vtx tau) p) (ct Pg Hl G p)) <= K
    have hG' := fun t (ht : t ∈ G) => hG t (List.Mem.tail _ ht)
    cases e : consB p tau with
    | true =>
      rw [e] at hb'
      exact qv_ht Pg Hl dP dH hsz c (fun p' => ct Pg Hl G p')
        (ct_nb Pg Hl G (fun t ht => And.intro (hG' t ht).1 (hG' t ht).2.1))
        (fun p' K' h' hb2 => ct_ht dP dH hsz c G hG' p' K' h' hb2) tau (vtx tau) p K (hG tau (List.Mem.head _)).2.2 h hb'
    | false =>
      rw [e] at hb'
      exact ct_ht dP dH hsz c G hG' p K h hb'

end

end Found.Pnp160

#print axioms Found.Pnp160.free_h
#print axioms Found.Pnp160.free_p
#print axioms Found.Pnp160.htL_mk
#print axioms Found.Pnp160.ar1
#print axioms Found.Pnp160.ar2
#print axioms Found.Pnp160.lt_of_room
#print axioms Found.Pnp160.room_child
#print axioms Found.Pnp160.qv_nbc
#print axioms Found.Pnp160.ct_nb
#print axioms Found.Pnp160.qv_nbl
#print axioms Found.Pnp160.qv_ht
#print axioms Found.Pnp160.ct_ht
