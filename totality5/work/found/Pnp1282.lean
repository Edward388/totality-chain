/-
  T330 piece 1282. found/Pnp1282 -- big-cone witnesses (route (a)-2, step (viii), part (b), PNP_MAP
  note 91 progress 35: a witness list is increasing (Inc) and each member is j or off J and a
  predecessor of a later member off J (Up). The cone list is such a list (cone_up, cone_inc); every
  member of a witness list is needed (up_need), so a witness list has at most |L| + 1 members when L
  holds the predecessors of j in G - J (up_count, from inc_count: an increasing list inside a list L'
  has at most |L'| members); and a witness list can be cut to any shorter length (up_trunc), so a
  cone list longer than M gives a witness of length exactly M + 1 (cone_wit)).

  Up, Inc; len_filt_out, inc_count, cone_up, cone_inc, up_need, up_count, up_trunc, cone_wit.
    * Up, Inc; inc_count, cone_up, cone_inc, up_count, up_trunc, cone_wit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1281

namespace Found.Pnp1282

open Found.Pnp1223 (Edge Pre rng filt mem_filt ne_beq)
open Found.Pnp1279 (beq_self eq_of_beq)
open Found.Pnp1280 (Need need_pre)
open Found.Pnp1281 (anyPr incl coneF coneL anyPr_true cone_need)

/-- Each member is j, or off J and a predecessor of a later member off J. -/
inductive Up (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : List Nat -> Prop
  | nil : Up pr J j []
  | cons (x : Nat) (l : List Nat) : Up pr J j l ->
      (x = j \/ (J x = false /\ Exists fun v => v ∈ l /\ J v = false /\ x ∈ pr v)) -> Up pr J j (x :: l)

/-- Increasing. -/
inductive Inc : List Nat -> Prop
  | nil : Inc []
  | cons (x : Nat) (l : List Nat) : (forall y, y ∈ l -> x < y) -> Inc l -> Inc (x :: l)

theorem len_filt_out (p : Nat -> Bool) (x : Nat) (hx : p x = false) : forall L : List Nat, x ∈ L ->
    (filt p L).length + 1 <= L.length
  | [], h => nomatch h
  | y :: L, h => by
    cases e : p y with
    | true =>
      have k : filt p (y :: L) = y :: filt p L := by
        show (match p y with | true => y :: filt p L | false => filt p L) = _
        rw [e]
      rw [k]
      cases h with
      | head => rw [hx] at e; exact Bool.noConfusion e
      | tail _ h' => exact Nat.succ_le_succ (len_filt_out p x hx L h')
    | false =>
      have k : filt p (y :: L) = filt p L := by
        show (match p y with | true => y :: filt p L | false => filt p L) = _
        rw [e]
      rw [k]
      exact Nat.succ_le_succ (Found.Pnp1223.len_filt p L)

/-- An increasing list inside L' has at most |L'| members. -/
theorem inc_count : forall (U : List Nat), Inc U -> forall (L' : List Nat), (forall y, y ∈ U -> y ∈ L') -> U.length <= L'.length
  | [], _, _, _ => Nat.zero_le _
  | x :: U, hU, L', h => by
    cases hU with
    | cons _ _ hlt hU' =>
      let p : Nat -> Bool := fun y => !(Nat.beq x y)
      have hpx : p x = false := by show (!(Nat.beq x x)) = false; rw [beq_self]; rfl
      have k1 := len_filt_out p x hpx L' (h x (List.Mem.head _))
      have k2 : U.length <= (filt p L').length := inc_count U hU' (filt p L') (fun y hy => by
        have hne : Not (x = y) := fun e => by rw [e] at hlt; exact Nat.lt_irrefl y (hlt y hy)
        refine mem_filt p y ?_ L' (h y (List.Mem.tail _ hy))
        show (!(Nat.beq x y)) = true
        rw [ne_beq x y hne]; rfl)
      exact Nat.le_trans (Nat.succ_le_succ k2) k1

theorem cone_up (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) :
    forall (us acc : List Nat), Up pr J j acc -> Up pr J j (coneF pr J j acc us)
  | [], _, h => h
  | u :: us, acc, h => by
    show Up pr J j (coneF pr J j (match incl pr J j u acc with | true => u :: acc | false => acc) us)
    cases hi : incl pr J j u acc with
    | false => exact cone_up pr J j us acc h
    | true =>
      refine cone_up pr J j us (u :: acc) (Up.cons u acc h ?_)
      cases hb : Nat.beq u j with
      | true => exact Or.inl (eq_of_beq u j hb)
      | false =>
        have h2 : (false || (!(J u) && anyPr pr J u acc)) = true := by rw [<- hb]; exact hi
        cases hJ : J u with
        | true => rw [hJ] at h2; exact Bool.noConfusion h2
        | false =>
          rw [hJ] at h2
          exact Or.inr ⟨rfl, anyPr_true pr J u acc h2⟩

theorem cone_inc (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) :
    forall (n : Nat) (acc : List Nat), Inc acc -> (forall y, y ∈ acc -> n <= y) -> Inc (coneF pr J j acc (rng n))
  | 0, _, h, _ => h
  | n + 1, acc, h, hy => by
    show Inc (coneF pr J j (match incl pr J j n acc with | true => n :: acc | false => acc) (rng n))
    cases incl pr J j n acc with
    | false => exact cone_inc pr J j n acc h (fun y hy' => Nat.le_of_succ_le (hy y hy'))
    | true =>
      refine cone_inc pr J j n (n :: acc) (Inc.cons n acc (fun y hy' => hy y hy') h) (fun y hy' => ?_)
      cases hy' with
      | head => exact Nat.le_refl _
      | tail _ q => exact Nat.le_of_succ_le (hy y q)

theorem up_need (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (l : List Nat) (h : Up pr J j l) :
    forall x, x ∈ l -> Need pr J j x := by
  induction h with
  | nil => exact fun _ hx => nomatch hx
  | cons x l _ hx ih =>
    intro y hy
    cases hy with
    | head =>
      cases hx with
      | inl e => rw [e]; exact Need.root
      | inr q =>
        obtain ⟨v, hv, hJv, hxv⟩ := q.2
        exact Need.step v x (ih v hv) hJv hxv q.1
    | tail _ hy' => exact ih y hy'

/-- A witness list has at most |L| + 1 members. -/
theorem up_count (G : List (Nat -> Option Nat)) (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat)
    (hE : forall i u, u ∈ pr i -> J i = false -> J u = false -> Edge G u i)
    (L : List Nat) (hL : forall u, Pre G J u j -> u ∈ L) (l : List Nat) (hu : Up pr J j l) (hi : Inc l) :
    l.length <= L.length + 1 :=
  inc_count l hi (j :: L) (fun y hy => by
    cases need_pre G pr J j hE y (up_need pr J j l hu y hy) with
    | inl e => rw [e]; exact List.Mem.head _
    | inr q => exact List.Mem.tail _ (hL y q))

theorem up_trunc (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) :
    forall (l : List Nat), Up pr J j l -> Inc l -> forall m, m <= l.length ->
      Exists fun l' : List Nat => Up pr J j l' /\ Inc l' /\ l'.length = m
  | [], _, _, m, hm => ⟨[], Up.nil, Inc.nil, Nat.le_antisymm (Nat.zero_le m) hm⟩
  | x :: l, hu, hi, m, hm => by
    cases Nat.lt_or_ge m (l.length + 1) with
    | inl hl =>
      cases hu with
      | cons _ _ hu' _ =>
        cases hi with
        | cons _ _ _ hi' => exact up_trunc pr J j l hu' hi' m (Nat.le_of_lt_succ hl)
    | inr hg => exact ⟨x :: l, hu, hi, Nat.le_antisymm hg hm⟩

/-- A cone list longer than M gives a witness of length M + 1. -/
theorem cone_wit (pr : Nat -> List Nat) (J : Nat -> Bool) (j M : Nat) (h : M < (coneL pr J j).length) :
    Exists fun l : List Nat => Up pr J j l /\ Inc l /\ l.length = M + 1 :=
  up_trunc pr J j (coneL pr J j) (cone_up pr J j (rng (j + 1)) [] Up.nil)
    (cone_inc pr J j (j + 1) [] Inc.nil (fun _ hy => nomatch hy)) (M + 1) h

end Found.Pnp1282

#print axioms Found.Pnp1282.len_filt_out
#print axioms Found.Pnp1282.inc_count
#print axioms Found.Pnp1282.cone_up
#print axioms Found.Pnp1282.cone_inc
#print axioms Found.Pnp1282.up_need
#print axioms Found.Pnp1282.up_count
#print axioms Found.Pnp1282.up_trunc
#print axioms Found.Pnp1282.cone_wit
