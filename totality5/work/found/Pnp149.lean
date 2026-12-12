/-
  T330 piece 149. found/Pnp149 -- tools for the existence of a code for the decoder of the
  matching switching lemma (proof complexity ladder, step 3: bounded-depth Frege).

  Vertices of a pair (vx), matched/free vertices and consistency (cons_share, free_of_cons,
  cons_disj), the mask of a term (cd, mkM: 0 = pair of r, 1 = pair of the path, 2 = new pair)
  and the selected pairs (sel_cd, cd_sel, sig_char, tau_eq), the count of free query vertices
  (cntF, rp_cnt: the replay uses at most that many answers; cnt_sig: at most twice the number
  of new pairs), answer indices (idx_ex), and the invariants of the induction (SP, HC, DO, Res,
  F0Inv) with the base case fin0 (budget 0: the decoder returns H without the path, which is r).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp148

namespace Found.Pnp149

open Found.Pnp115 (Pw mem_cons_cases beq_eq)
open Found.Pnp116 (mem_app mem_app_l mem_app_r anyL_ex len_app)
open Found.Pnp133 (Cons Compat Mt cons_symm compat_mono)
open Found.Pnp139 (bsel usedP usedH)
open Found.Pnp141 (vtx memP subB consB allP eqP consPB)
open Found.Pnp142 (memP_mem memP_false subB_mem allP_mem)
open Found.Pnp146 (diffP selMask getD matchedB rp mem_selMask mem_diffP diffP_mem mkPair dec)
open Found.Pnp147 (Idx matchedB_mono)

/-! Vertices. -/

def InU (Pg Hl : List Nat) (v : Bool × Nat) : Prop := (v.1 = true -> v.2 ∈ Pg) /\ (v.1 = false -> v.2 ∈ Hl)

def vx (c : Nat × Nat) : List (Bool × Nat) := [(true, c.1), (false, c.2)]

theorem vx_cases (c : Nat × Nat) (v : Bool × Nat) (h : v ∈ vx c) : v = (true, c.1) \/ v = (false, c.2) := by
  cases mem_cons_cases h with
  | inl e => exact Or.inl e
  | inr h2 =>
    cases mem_cons_cases h2 with
    | inl e => exact Or.inr e
    | inr h3 => exact nomatch h3

theorem pair_eq (a b : Nat × Nat) (h1 : a.1 = b.1) (h2 : a.2 = b.2) : a = b := by
  show (a.1, a.2) = (b.1, b.2)
  rw [h1, h2]

theorem matched_of (v : Bool × Nat) (c : Nat × Nat) (L : List (Nat × Nat)) (hc : c ∈ L) (hv : v ∈ vx c) :
    matchedB v L = true := by
  cases vx_cases c v hv with
  | inl e =>
    rw [e]
    exact Found.Pnp115.anyL_true (fun x : Nat × Nat => Nat.beq x.1 c.1) c (Found.Pnp115.beq_self c.1) L hc
  | inr e =>
    rw [e]
    exact Found.Pnp115.anyL_true (fun x : Nat × Nat => Nat.beq x.2 c.2) c (Found.Pnp115.beq_self c.2) L hc

theorem matched_ex (v : Bool × Nat) (L : List (Nat × Nat)) (h : matchedB v L = true) :
    Exists fun c => c ∈ L /\ v ∈ vx c := by
  cases v with
  | mk b n =>
    cases b with
    | true =>
      cases anyL_ex (fun x : Nat × Nat => Nat.beq x.1 n) L h with
      | intro c hc =>
        have e : c.1 = n := beq_eq _ _ hc.2
        refine Exists.intro c (And.intro hc.1 ?_)
        show (true, n) ∈ [(true, c.1), (false, c.2)]
        rw [e]
        exact List.Mem.head _
    | false =>
      cases anyL_ex (fun x : Nat × Nat => Nat.beq x.2 n) L h with
      | intro c hc =>
        have e : c.2 = n := beq_eq _ _ hc.2
        refine Exists.intro c (And.intro hc.1 ?_)
        show (false, n) ∈ [(true, c.1), (false, c.2)]
        rw [e]
        exact List.Mem.tail _ (List.Mem.head _)

theorem vtx_of (tau : List (Nat × Nat)) (c : Nat × Nat) (hc : c ∈ tau) (v : Bool × Nat) (hv : v ∈ vx c) : v ∈ vtx tau :=
  Found.Pnp119.mem_cm_of vx v c hv tau hc

theorem vtx_inv (tau : List (Nat × Nat)) (v : Bool × Nat) (h : v ∈ vtx tau) : Exists fun c => c ∈ tau /\ v ∈ vx c :=
  Found.Pnp119.mem_cm vx v tau h

theorem cons_share (a b : Nat × Nat) (h : Cons a b) (v : Bool × Nat) (ha : v ∈ vx a) (hb : v ∈ vx b) : a = b := by
  cases vx_cases a v ha with
  | inl e1 =>
    cases vx_cases b v hb with
    | inl e2 =>
      have t := e1.symm.trans e2
      injection t with _ t2
      exact pair_eq a b t2 (h.1 t2)
    | inr e2 =>
      have t := e1.symm.trans e2
      injection t with t1 _
      exact Bool.noConfusion t1
  | inr e1 =>
    cases vx_cases b v hb with
    | inl e2 =>
      have t := e1.symm.trans e2
      injection t with t1 _
      exact Bool.noConfusion t1
    | inr e2 =>
      have t := e1.symm.trans e2
      injection t with _ t2
      exact pair_eq a b (h.2 t2) t2

theorem free_of_cons (c : Nat × Nat) (L : List (Nat × Nat)) (hc : forall b, b ∈ L -> Cons c b) (hn : Not (c ∈ L))
    (v : Bool × Nat) (hv : v ∈ vx c) : matchedB v L = false := by
  cases e : matchedB v L with
  | false => rfl
  | true =>
    cases matched_ex v L e with
    | intro b hb =>
      have q : c = b := cons_share c b (hc b hb.1) v hv hb.2
      exact absurd (by rw [q]; exact hb.1) hn

theorem pig_ne (a b : Nat × Nat) (P : List (Nat × Nat)) (ha : forall v, v ∈ vx a -> matchedB v P = true)
    (hb : forall v, v ∈ vx b -> matchedB v P = false) : Not (a.1 = b.1) := fun e => by
  have t1 := ha (true, a.1) (List.Mem.head _)
  have t2 := hb (true, b.1) (List.Mem.head _)
  rw [e] at t1
  rw [t1] at t2
  exact Bool.noConfusion t2

theorem hole_ne (a b : Nat × Nat) (P : List (Nat × Nat)) (ha : forall v, v ∈ vx a -> matchedB v P = true)
    (hb : forall v, v ∈ vx b -> matchedB v P = false) : Not (a.2 = b.2) := fun e => by
  have t1 := ha (false, a.2) (List.Mem.tail _ (List.Mem.head _))
  have t2 := hb (false, b.2) (List.Mem.tail _ (List.Mem.head _))
  rw [e] at t1
  rw [t1] at t2
  exact Bool.noConfusion t2

theorem cons_disj (a b : Nat × Nat) (P : List (Nat × Nat)) (ha : forall v, v ∈ vx a -> matchedB v P = true)
    (hb : forall v, v ∈ vx b -> matchedB v P = false) : Cons a b :=
  And.intro (fun e => absurd e (pig_ne a b P ha hb)) (fun e => absurd e (hole_ne a b P ha hb))

theorem inU_of (Pg Hl : List Nat) (a : Nat × Nat) (h : a.1 ∈ Pg /\ a.2 ∈ Hl) (v : Bool × Nat) (hv : v ∈ vx a) :
    InU Pg Hl v := by
  cases vx_cases a v hv with
  | inl e => rw [e]; exact And.intro (fun _ => h.1) (fun f => Bool.noConfusion f)
  | inr e => rw [e]; exact And.intro (fun f => Bool.noConfusion f) (fun _ => h.2)

theorem r_notin (Pg Hl : List Nat) (r : List (Nat × Nat)) (hU : forall v, InU Pg Hl v -> matchedB v r = false)
    (c : Nat × Nat) (hc : c ∈ r) (L : List (Nat × Nat)) (hL : forall d, d ∈ L -> d.1 ∈ Pg /\ d.2 ∈ Hl) :
    Not (c ∈ L) := fun h => by
  have t1 := hU (true, c.1) (inU_of Pg Hl c (hL c h) (true, c.1) (List.Mem.head _))
  rw [matched_of (true, c.1) c r hc (List.Mem.head _)] at t1
  exact Bool.noConfusion t1

theorem path_free (Pg Hl : List Nat) (r : List (Nat × Nat)) (hU : forall v, InU Pg Hl v -> matchedB v r = false)
    (a : Nat × Nat) (h : a.1 ∈ Pg /\ a.2 ∈ Hl) : forall v, v ∈ vx a -> matchedB v r = false :=
  fun v hv => hU v (inU_of Pg Hl a h v hv)

/-! Membership tests. -/

theorem eqP_self (a : Nat × Nat) : eqP a a = true := by
  show (Nat.beq a.1 a.1 && Nat.beq a.2 a.2) = true
  rw [Found.Pnp115.beq_self a.1, Found.Pnp115.beq_self a.2] <;> rfl

theorem memP_true (a : Nat × Nat) (L : List (Nat × Nat)) (h : a ∈ L) : memP a L = true :=
  Found.Pnp115.anyL_true (eqP a) a (eqP_self a) L h

theorem subB_true (H : List (Nat × Nat)) : forall tau : List (Nat × Nat), (forall a, a ∈ tau -> a ∈ H) -> subB tau H = true
  | [], _ => rfl
  | a :: tau, h => by
    show (memP a H && allP (fun a => memP a H) tau) = true
    rw [memP_true a H (h a (List.Mem.head tau))]
    exact subB_true H tau (fun b hb => h b (List.Mem.tail a hb))

theorem consPB_true (a b : Nat × Nat) (h : consPB a b = true) : Cons a b := by
  have h' : (match Nat.beq a.1 b.1, Nat.beq a.2 b.2 with
    | true, true => true | false, false => true | true, false => false | false, true => false) = true := h
  cases e1 : Nat.beq a.1 b.1 with
  | true =>
    cases e2 : Nat.beq a.2 b.2 with
    | true => exact And.intro (fun _ => beq_eq _ _ e2) (fun _ => beq_eq _ _ e1)
    | false => rw [e1, e2] at h'; exact Bool.noConfusion h'
  | false =>
    cases e2 : Nat.beq a.2 b.2 with
    | true => rw [e1, e2] at h'; exact Bool.noConfusion h'
    | false =>
      exact And.intro (fun e => absurd e (Found.Pnp133.ne_of_beq_false _ _ e1))
        (fun e => absurd e (Found.Pnp133.ne_of_beq_false _ _ e2))

theorem consB_true (p tau : List (Nat × Nat)) (h : consB p tau = true) :
    forall a, a ∈ tau -> forall b, b ∈ p -> Cons a b :=
  fun a ha b hb => consPB_true a b
    (allP_mem (fun b => consPB a b) p (allP_mem (fun a => allP (fun b => consPB a b) p) tau h a ha) b hb)

/-! Masks. -/

def cd (r p : List (Nat × Nat)) (a : Nat × Nat) : Nat := bsel (memP a r) 0 (bsel (memP a p) 1 2)

def mkM (r p : List (Nat × Nat)) : List (Nat × Nat) -> List Nat
  | [] => []
  | a :: t => cd r p a :: mkM r p t

theorem sel_cd (r p : List (Nat × Nat)) (k : Nat) (a : Nat × Nat) :
    forall t : List (Nat × Nat), a ∈ selMask k t (mkM r p t) -> cd r p a = k
  | [], h => nomatch h
  | x :: t, h => by
    have h' : a ∈ bsel (Nat.beq (cd r p x) k) (x :: selMask k t (mkM r p t)) (selMask k t (mkM r p t)) := h
    cases e : Nat.beq (cd r p x) k with
    | true =>
      rw [e] at h'
      cases mem_cons_cases h' with
      | inl q => rw [q]; exact beq_eq _ _ e
      | inr h2 => exact sel_cd r p k a t h2
    | false =>
      rw [e] at h'
      exact sel_cd r p k a t h'

theorem cd_sel (r p : List (Nat × Nat)) (k : Nat) (a : Nat × Nat) (hk : cd r p a = k) :
    forall t : List (Nat × Nat), a ∈ t -> a ∈ selMask k t (mkM r p t)
  | [], h => nomatch h
  | x :: t, h => by
    show a ∈ bsel (Nat.beq (cd r p x) k) (x :: selMask k t (mkM r p t)) (selMask k t (mkM r p t))
    cases mem_cons_cases h with
    | inl q =>
      rw [<- q, hk, Found.Pnp115.beq_self k]
      exact List.Mem.head _
    | inr h2 =>
      cases Nat.beq (cd r p x) k with
      | true => exact List.Mem.tail x (cd_sel r p k a hk t h2)
      | false => exact cd_sel r p k a hk t h2

theorem cd_lt (r p : List (Nat × Nat)) (a : Nat × Nat) : cd r p a < 3 := by
  show bsel (memP a r) 0 (bsel (memP a p) 1 2) < 3
  cases memP a r with
  | true => exact Nat.zero_lt_succ _
  | false =>
    cases memP a p with
    | true => exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
    | false => exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))

theorem mkM_lt (r p : List (Nat × Nat)) : forall (t : List (Nat × Nat)) (c : Nat), c ∈ mkM r p t -> c < 3
  | [], _, h => nomatch h
  | a :: t, c, h => by
    have h' : c ∈ cd r p a :: mkM r p t := h
    cases mem_cons_cases h' with
    | inl q => rw [q]; exact cd_lt r p a
    | inr h2 => exact mkM_lt r p t c h2

theorem len_mkM (r p : List (Nat × Nat)) : forall t : List (Nat × Nat), (mkM r p t).length = t.length
  | [] => rfl
  | _ :: t => congrArg (fun n => n + 1) (len_mkM r p t)

theorem len_sel (k : Nat) : forall (t : List (Nat × Nat)) (m : List Nat), (selMask k t m).length <= t.length
  | [], _ => Nat.le_refl 0
  | _ :: _, [] => Nat.zero_le _
  | x :: t, b :: m => by
    show (bsel (Nat.beq b k) (x :: selMask k t m) (selMask k t m)).length <= t.length + 1
    cases Nat.beq b k with
    | true => exact Nat.succ_le_succ (len_sel k t m)
    | false => exact Nat.le_succ_of_le (len_sel k t m)

theorem pw_sel (R : Nat × Nat -> Nat × Nat -> Prop) (k : Nat) :
    forall (t : List (Nat × Nat)) (m : List Nat), Pw R t -> Pw R (selMask k t m)
  | [], _, _ => True.intro
  | _ :: _, [], _ => True.intro
  | x :: t, b :: m, h => by
    show Pw R (bsel (Nat.beq b k) (x :: selMask k t m) (selMask k t m))
    cases Nat.beq b k with
    | true => exact And.intro (fun c hc => h.1 c (mem_selMask k c t m hc)) (pw_sel R k t m h.2)
    | false => exact pw_sel R k t m h.2

theorem pw_app {α : Type} (R : α -> α -> Prop) : forall (A B : List α), Pw R A -> Pw R B ->
    (forall a, a ∈ A -> forall b, b ∈ B -> R a b) -> Pw R (A ++ B)
  | [], _, _, hB, _ => hB
  | a :: A, B, hA, hB, h =>
    And.intro (fun b hb => by
        cases mem_app b A B hb with
        | inl q => exact hA.1 b q
        | inr q => exact h a (List.Mem.head A) b q)
      (pw_app R A B hA.2 hB (fun x hx y hy => h x (List.Mem.tail a hx) y hy))

/-- The new pairs: in t0, not in r, not in the path. -/
theorem sig_char (r p t0 : List (Nat × Nat)) (a : Nat × Nat) (h : a ∈ selMask 2 t0 (mkM r p t0)) :
    a ∈ t0 /\ memP a r = false /\ memP a p = false := by
  have hc : bsel (memP a r) 0 (bsel (memP a p) 1 2) = 2 := sel_cd r p 2 a t0 h
  refine And.intro (mem_selMask 2 a t0 _ h) ?_
  cases e1 : memP a r with
  | true =>
    rw [e1] at hc
    have h0 : (0 : Nat) = 2 := hc
    exact Nat.noConfusion h0
  | false =>
    rw [e1] at hc
    cases e2 : memP a p with
    | true =>
      rw [e2] at hc
      have h1 : (1 : Nat) = 2 := hc
      exact Nat.noConfusion h1 (fun h0 => Nat.noConfusion h0)
    | false => exact And.intro rfl rfl

theorem cd_two (r p : List (Nat × Nat)) (a : Nat × Nat) (h1 : memP a r = false) (h2 : memP a p = false) : cd r p a = 2 := by
  show bsel (memP a r) 0 (bsel (memP a p) 1 2) = 2
  rw [h1, h2] <;> rfl

theorem sig_mem (r p t0 : List (Nat × Nat)) (a : Nat × Nat) (ha : a ∈ t0) (h1 : Not (a ∈ r)) (h2 : Not (a ∈ p)) :
    a ∈ selMask 2 t0 (mkM r p t0) := by
  have e1 : memP a r = false := by
    cases e : memP a r with
    | false => rfl
    | true => exact absurd (memP_mem a r e) h1
  have e2 : memP a p = false := by
    cases e : memP a p with
    | false => rfl
    | true => exact absurd (memP_mem a p e) h2
  exact cd_sel r p 2 a (cd_two r p a e1 e2) t0 ha

/-- Removing the pairs marked 0 is removing the pairs of r. -/
theorem tau_eq (r p t0 : List (Nat × Nat)) : diffP t0 (selMask 0 t0 (mkM r p t0)) = diffP t0 r :=
  Found.Pnp147.diffP_congr _ _ t0 (fun a ha => by
    cases e : memP a r with
    | true =>
      have hc : cd r p a = 0 := by
        show bsel (memP a r) 0 (bsel (memP a p) 1 2) = 0
        rw [e] <;> rfl
      exact memP_true a _ (cd_sel r p 0 a hc t0 ha)
    | false =>
      cases e2 : memP a (selMask 0 t0 (mkM r p t0)) with
      | false => rfl
      | true =>
        have hc : bsel (memP a r) 0 (bsel (memP a p) 1 2) = 0 := sel_cd r p 0 a t0 (memP_mem a _ e2)
        rw [e] at hc
        cases e3 : memP a p with
        | true =>
          rw [e3] at hc
          have h' : (1 : Nat) = 0 := hc
          exact Nat.noConfusion h'
        | false =>
          rw [e3] at hc
          have h' : (2 : Nat) = 0 := hc
          exact Nat.noConfusion h')

/-! Counting free query vertices. -/

def cntF (P : List (Nat × Nat)) : List (Bool × Nat) -> Nat
  | [] => 0
  | v :: vs => bsel (matchedB v P) (cntF P vs) (cntF P vs + 1)

theorem cntF_mono (P P' : List (Nat × Nat)) (hs : forall c, c ∈ P -> c ∈ P') :
    forall vs : List (Bool × Nat), cntF P' vs <= cntF P vs
  | [] => Nat.le_refl 0
  | v :: vs => by
    show bsel (matchedB v P') (cntF P' vs) (cntF P' vs + 1) <= bsel (matchedB v P) (cntF P vs) (cntF P vs + 1)
    have ih := cntF_mono P P' hs vs
    cases e : matchedB v P with
    | true =>
      rw [matchedB_mono v P P' e hs]
      exact ih
    | false =>
      cases matchedB v P' with
      | true => exact Nat.le_succ_of_le ih
      | false => exact Nat.succ_le_succ ih

/-- The replay uses at most as many answers as there are free query vertices. -/
theorem rp_cnt (C : List (Bool × Nat)) (p : List (Nat × Nat)) : forall (vs : List (Bool × Nat))
    (nw : List (Nat × Nat)) (A : List Nat) (B : Nat), B <= (rp C vs p nw A B).2.2 + cntF (nw ++ p) vs
  | [], _, _, B => Nat.le_refl B
  | _ :: _, _, _, 0 => Nat.zero_le _
  | _ :: _, _, [], b + 1 => Nat.le_add_right (b + 1) _
  | v :: vs, nw, a :: A, b + 1 => by
    show b + 1 <= (bsel (matchedB v (nw ++ p)) (rp C vs p nw (a :: A) (b + 1))
        (rp C vs p (mkPair v (getD (true, 0) C a) :: nw) A b)).2.2 +
      bsel (matchedB v (nw ++ p)) (cntF (nw ++ p) vs) (cntF (nw ++ p) vs + 1)
    cases matchedB v (nw ++ p) with
    | true => exact rp_cnt C p vs nw (a :: A) (b + 1)
    | false =>
      have ih := rp_cnt C p vs (mkPair v (getD (true, 0) C a) :: nw) A b
      have hm := cntF_mono (nw ++ p) (mkPair v (getD (true, 0) C a) :: (nw ++ p)) (fun c hc => List.Mem.tail _ hc) vs
      exact Nat.succ_le_succ (Nat.le_trans ih (Nat.add_le_add_left hm _))

theorem cnt2 (P : List (Nat × Nat)) (u w : Bool × Nat) (V : List (Bool × Nat)) : cntF P (u :: w :: V) <= cntF P V + 1 + 1 := by
  have h1 : cntF P (w :: V) <= cntF P V + 1 := by
    show bsel (matchedB w P) (cntF P V) (cntF P V + 1) <= cntF P V + 1
    cases matchedB w P with
    | true => exact Nat.le_succ _
    | false => exact Nat.le_refl _
  show bsel (matchedB u P) (cntF P (w :: V)) (cntF P (w :: V) + 1) <= cntF P V + 1 + 1
  cases matchedB u P with
  | true => exact Nat.le_succ_of_le h1
  | false => exact Nat.succ_le_succ h1

theorem two_le (c s : Nat) (h : c <= s + s) : c + 1 + 1 <= (s + 1) + (s + 1) := by
  have h1 : c + 1 <= s + (s + 1) := Nat.succ_le_succ h
  have h2 : c + 1 <= (s + 1) + s := Nat.le_trans h1 (Nat.le_of_eq (Nat.add_comm s (s + 1)))
  exact Nat.succ_le_succ h2

/-- The free vertices of the restricted term are at most twice the new pairs. -/
theorem cnt_sig (r p : List (Nat × Nat)) : forall t0 : List (Nat × Nat),
    cntF p (vtx (diffP t0 r)) <= (selMask 2 t0 (mkM r p t0)).length + (selMask 2 t0 (mkM r p t0)).length
  | [] => Nat.le_refl 0
  | x :: t => by
    have ih := cnt_sig r p t
    show cntF p (vtx (bsel (memP x r) (diffP t r) (x :: diffP t r))) <=
      (bsel (Nat.beq (cd r p x) 2) (x :: selMask 2 t (mkM r p t)) (selMask 2 t (mkM r p t))).length +
      (bsel (Nat.beq (cd r p x) 2) (x :: selMask 2 t (mkM r p t)) (selMask 2 t (mkM r p t))).length
    cases e : memP x r with
    | true =>
      have hc : cd r p x = 0 := by
        show bsel (memP x r) 0 (bsel (memP x p) 1 2) = 0
        rw [e] <;> rfl
      rw [hc]
      exact ih
    | false =>
      cases e2 : memP x p with
      | true =>
        have hc : cd r p x = 1 := by
          show bsel (memP x r) 0 (bsel (memP x p) 1 2) = 1
          rw [e, e2] <;> rfl
        rw [hc]
        have hx : x ∈ p := memP_mem x p e2
        have m1 : matchedB (true, x.1) p = true := matched_of (true, x.1) x p hx (List.Mem.head _)
        have m2 : matchedB (false, x.2) p = true := matched_of (false, x.2) x p hx (List.Mem.tail _ (List.Mem.head _))
        show bsel (matchedB (true, x.1) p) (cntF p ((false, x.2) :: vtx (diffP t r)))
            (cntF p ((false, x.2) :: vtx (diffP t r)) + 1) <= _
        rw [m1]
        show bsel (matchedB (false, x.2) p) (cntF p (vtx (diffP t r))) (cntF p (vtx (diffP t r)) + 1) <= _
        rw [m2]
        exact ih
      | false =>
        have hc : cd r p x = 2 := cd_two r p x e e2
        rw [hc]
        show cntF p ((true, x.1) :: (false, x.2) :: vtx (diffP t r)) <=
          ((selMask 2 t (mkM r p t)).length + 1) + ((selMask 2 t (mkM r p t)).length + 1)
        exact Nat.le_trans (cnt2 p (true, x.1) (false, x.2) (vtx (diffP t r))) (two_le _ _ ih)

/-! Answer indices. -/

theorem idx_get (u : Nat) : forall C : List (Bool × Nat), (Exists fun c => c ∈ C /\ c.2 = u) ->
    Exists fun a => a < C.length /\ (getD (true, 0) C a).2 = u
  | [], h => by
    cases h with
    | intro c hc => exact nomatch hc.1
  | d :: C, h => by
    cases h with
    | intro c hc =>
      cases mem_cons_cases hc.1 with
      | inl e =>
        refine Exists.intro 0 (And.intro (Nat.zero_lt_succ _) ?_)
        show d.2 = u
        rw [<- e]
        exact hc.2
      | inr h2 =>
        cases idx_get u C (Exists.intro c (And.intro h2 hc.2)) with
        | intro a ha => exact Exists.intro (a + 1) (And.intro (Nat.succ_lt_succ ha.1) ha.2)

theorem idx_ex (C : List (Bool × Nat)) : forall q : List ((Bool × Nat) × Nat),
    (forall e, e ∈ q -> Exists fun c => c ∈ C /\ c.2 = e.2) ->
    Exists fun ans : List Nat => Idx C q ans /\ ans.length = q.length /\ forall a, a ∈ ans -> a < C.length
  | [], _ => Exists.intro [] (And.intro True.intro (And.intro rfl (fun _ ha => nomatch ha)))
  | e :: q, h => by
    cases idx_get e.2 C (h e (List.Mem.head q)) with
    | intro a ha =>
      cases idx_ex C q (fun e' he' => h e' (List.Mem.tail e he')) with
      | intro ans hans =>
        refine Exists.intro (a :: ans) (And.intro (And.intro ha.2 hans.1)
          (And.intro (congrArg (fun n => n + 1) hans.2.1) (fun b hb => ?_)))
        cases mem_cons_cases hb with
        | inl q0 => rw [q0]; exact ha.1
        | inr h2 => exact hans.2.2 b h2

/-! Small arithmetic and list facts. -/

theorem split_at {α : Type} : forall (n : Nat) (q : List α), n <= q.length ->
    Exists fun q1 : List α => Exists fun q2 : List α => q = q1 ++ q2 /\ q1.length = n
  | 0, q, _ => Exists.intro [] (Exists.intro q (And.intro rfl rfl))
  | n + 1, [], h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, a :: q, h => by
    cases split_at n q (Nat.le_of_succ_le_succ h) with
    | intro q1 h1 =>
      cases h1 with
      | intro q2 h2 =>
        refine Exists.intro (a :: q1) (Exists.intro q2 (And.intro ?_ (congrArg (fun k => k + 1) h2.2)))
        rw [h2.1] <;> rfl

theorem le_or_gt' : forall a b : Nat, a <= b \/ b < a
  | 0, b => Or.inl (Nat.zero_le b)
  | a + 1, 0 => Or.inr (Nat.zero_lt_succ a)
  | a + 1, b + 1 => (le_or_gt' a b).elim (fun h => Or.inl (Nat.succ_le_succ h)) (fun h => Or.inr (Nat.succ_lt_succ h))

theorem ex_add : forall (c b : Nat), c <= b -> Exists fun b' => b = b' + c
  | 0, b, _ => Exists.intro b rfl
  | c + 1, 0, h => absurd h (Nat.not_succ_le_zero c)
  | c + 1, b + 1, h => by
    cases ex_add c b (Nat.le_of_succ_le_succ h) with
    | intro b' hb =>
      refine Exists.intro b' ?_
      rw [hb] <;> rfl

theorem add_cancel_l : forall (a x y : Nat), a + x <= a + y -> x <= y
  | 0, x, y, h => Nat.le_trans (Nat.le_of_eq (Nat.zero_add x).symm) (Nat.le_trans h (Nat.le_of_eq (Nat.zero_add y)))
  | a + 1, x, y, h => by
    have e1 : (a + 1) + x = (a + x) + 1 := Nat.succ_add a x
    have e2 : (a + 1) + y = (a + y) + 1 := Nat.succ_add a y
    have h' : (a + x) + 1 <= (a + y) + 1 := Nat.le_trans (Nat.le_of_eq e1.symm) (Nat.le_trans h (Nat.le_of_eq e2))
    exact add_cancel_l a x y (Nat.le_of_succ_le_succ h')

theorem app_nil' {α : Type} : forall l : List α, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (app_nil' l)

/-! The invariants of the induction. -/

/-- Properties of the new pairs S at path p. -/
def SP (r p S : List (Nat × Nat)) : Prop :=
  (forall c, c ∈ S -> forall v, v ∈ vx c -> matchedB v p = false /\ matchedB v r = false) /\
  Compat (S ++ (p ++ r)) (S ++ (p ++ r)) /\ Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) S

/-- The hybrid H at path p with new pairs S. -/
def HC (Pg Hl : List Nat) (r p S : List (Nat × Nat)) (FV : List (Bool × Nat)) (H : List (Nat × Nat)) : Prop :=
  (forall c, c ∈ H -> c ∈ r \/ c ∈ p \/ c ∈ S) /\ (forall c, c ∈ r -> c ∈ H) /\ (forall c, c ∈ p -> c ∈ H) /\
  (forall c, c ∈ S -> c ∈ H) /\ (forall v, InU Pg Hl v -> matchedB v H = false -> Exists fun c => c ∈ FV /\ c.2 = v.2)

/-- A code decoding H back to r. -/
def DO (F : List (List (Nat × Nat))) (FV : List (Bool × Nat)) (r : List (Nat × Nat)) (w : Nat)
    (p S : List (Nat × Nat)) (b : Nat) (H : List (Nat × Nat)) : Prop :=
  Exists fun masks : List (List Nat) => Exists fun ans : List Nat =>
    ans.length = b /\ masks.length <= b /\ b <= S.length + S.length /\
    (forall a, a ∈ ans -> a < w + w + FV.length) /\ (forall mk, mk ∈ masks -> mk.length <= w /\ forall c, c ∈ mk -> c < 3) /\
    (forall c, c ∈ dec F FV masks H p ans b -> c ∈ r) /\ (forall c, c ∈ r -> c ∈ dec F FV masks H p ans b)

def Res (Pg Hl : List Nat) (r : List (Nat × Nat)) (F : List (List (Nat × Nat))) (w : Nat)
    (p : List (Nat × Nat)) (b : Nat) : Prop :=
  Exists fun S : List (Nat × Nat) => (forall c, c ∈ S -> Exists fun t => t ∈ F /\ c ∈ t) /\ SP r p S /\
    forall FV H, HC Pg Hl r p S FV H -> DO F FV r w p S b H

/-- The terms before the current one are not contained in any matching containing r and p. -/
def F0Inv (r p : List (Nat × Nat)) (F0 : List (List (Nat × Nat))) : Prop :=
  forall u, u ∈ F0 -> forall H' : List (Nat × Nat), Compat H' H' -> (forall c, c ∈ r -> c ∈ H') ->
    (forall c, c ∈ p -> c ∈ H') -> subB u H' = false

theorem base_compat (Pg Hl : List Nat) (r p L : List (Nat × Nat)) (hr : Compat r r)
    (hU : forall v, InU Pg Hl v -> matchedB v r = false) (hM : Mt Pg Hl (L ++ p)) : Compat (p ++ r) (p ++ r) := by
  have hpr : forall a, a ∈ p -> forall b, b ∈ r -> Cons b a := fun a ha b hb =>
    cons_disj b a r (fun v hv => matched_of v b r hb hv)
      (path_free Pg Hl r hU a (hM.rng a (mem_app_r a p L ha)))
  intro a ha b hb
  cases mem_app a p r ha with
  | inl a1 =>
    cases mem_app b p r hb with
    | inl b1 => exact hM.cons a (mem_app_r a p L a1) b (mem_app_r b p L b1)
    | inr b2 => exact cons_symm _ _ (hpr a a1 b b2)
  | inr a2 =>
    cases mem_app b p r hb with
    | inl b1 => exact hpr b b1 a a2
    | inr b2 => exact hr a a2 b b2

/-- Budget 0: the decoder returns H without the path, which is r. -/
theorem fin0 (Pg Hl : List Nat) (r : List (Nat × Nat)) (F : List (List (Nat × Nat))) (w : Nat)
    (p L : List (Nat × Nat)) (hr : Compat r r) (hU : forall v, InU Pg Hl v -> matchedB v r = false)
    (hM : Mt Pg Hl (L ++ p)) : Res Pg Hl r F w p 0 := by
  refine Exists.intro [] (And.intro (fun c hc => nomatch hc) <| And.intro (And.intro (fun c hc => nomatch hc)
    (And.intro (base_compat Pg Hl r p L hr hU hM) True.intro)) (fun FV H hH => ?_))
  refine Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro (Nat.le_refl 0) (And.intro (Nat.zero_le _)
    (And.intro (fun _ ha => nomatch ha) (And.intro (fun _ hm => nomatch hm) (And.intro ?_ ?_)))))))
  · intro c hc
    have m := mem_diffP p c H hc
    cases hH.1 c m.1 with
    | inl h1 => exact h1
    | inr h2 =>
      cases h2 with
      | inl h3 => exact absurd h3 m.2
      | inr h4 => exact nomatch h4
  · intro c hc
    exact diffP_mem p c (r_notin Pg Hl r hU c hc p (fun d hd => hM.rng d (mem_app_r d p L hd))) H (hH.2.1 c hc)

end Found.Pnp149

#print axioms Found.Pnp149.vx_cases
#print axioms Found.Pnp149.pair_eq
#print axioms Found.Pnp149.matched_of
#print axioms Found.Pnp149.matched_ex
#print axioms Found.Pnp149.vtx_of
#print axioms Found.Pnp149.vtx_inv
#print axioms Found.Pnp149.cons_share
#print axioms Found.Pnp149.free_of_cons
#print axioms Found.Pnp149.pig_ne
#print axioms Found.Pnp149.hole_ne
#print axioms Found.Pnp149.cons_disj
#print axioms Found.Pnp149.inU_of
#print axioms Found.Pnp149.r_notin
#print axioms Found.Pnp149.path_free
#print axioms Found.Pnp149.eqP_self
#print axioms Found.Pnp149.memP_true
#print axioms Found.Pnp149.subB_true
#print axioms Found.Pnp149.consPB_true
#print axioms Found.Pnp149.consB_true
#print axioms Found.Pnp149.sel_cd
#print axioms Found.Pnp149.cd_sel
#print axioms Found.Pnp149.cd_lt
#print axioms Found.Pnp149.mkM_lt
#print axioms Found.Pnp149.len_mkM
#print axioms Found.Pnp149.len_sel
#print axioms Found.Pnp149.pw_sel
#print axioms Found.Pnp149.pw_app
#print axioms Found.Pnp149.sig_char
#print axioms Found.Pnp149.cd_two
#print axioms Found.Pnp149.sig_mem
#print axioms Found.Pnp149.tau_eq
#print axioms Found.Pnp149.cntF_mono
#print axioms Found.Pnp149.rp_cnt
#print axioms Found.Pnp149.cnt2
#print axioms Found.Pnp149.two_le
#print axioms Found.Pnp149.cnt_sig
#print axioms Found.Pnp149.idx_get
#print axioms Found.Pnp149.idx_ex
#print axioms Found.Pnp149.split_at
#print axioms Found.Pnp149.le_or_gt'
#print axioms Found.Pnp149.ex_add
#print axioms Found.Pnp149.add_cancel_l
#print axioms Found.Pnp149.app_nil'
#print axioms Found.Pnp149.base_compat
#print axioms Found.Pnp149.fin0
