/-
  T330 piece 150. found/Pnp150 -- existence of a code for the decoder of the matching switching
  lemma (proof complexity ladder, step 3: bounded-depth Frege).

  Along a branch x of the canonical tree of the restricted DNF rmap r F', below the path p, for
  every budget b <= |x.1| there is a set S of new pairs such that every hybrid H made of r, p and
  S (with its free vertices listed in FV) has a code (masks, answer indices) of the right sizes
  with dec F FV masks H p ans b = r (as sets). The proof follows the branch term by term: the
  processed term t0 is the first term of F contained in H (first_seg pieces), its new pairs sg are
  removed and the queried answers are replayed (qv_rp); the next hybrid is the old one with sg
  replaced by the answered pairs. Main results: core, goal_all, exists_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp149

namespace Found.Pnp150

open Found.Pnp115 (Pw mem_cons_cases)
open Found.Pnp116 (mem_app mem_app_l mem_app_r len_app)
open Found.Pnp133 (Cons Compat Mt cons_symm compat_mono)
open Found.Pnp136 (MT brs)
open Found.Pnp139 (bsel usedP usedH)
open Found.Pnp141 (vtx memP subB consB ct qv)
open Found.Pnp142 (memP_mem memP_false subB_mem consB_false end_inc)
open Found.Pnp146 (diffP rmap selMask firstSub firstSub_eq mem_diffP diffP_mem mem_selMask matchedB rp dec)
open Found.Pnp147 (mkP pq pushQ Idx AnsOk qv_rp matchedB_mono mem_pushQ_nw)
open Found.Pnp148 (notsub_of incons_notsub mat_of_matchedB matched_notsub app_assoc' rmap_split ct_seg)
open Found.Pnp149 (InU vx matched_of matched_ex vtx_of free_of_cons pig_ne cons_disj r_notin memP_true
  subB_true consB_true mkM sig_char sig_mem tau_eq len_mkM mkM_lt len_sel pw_sel pw_app cntF rp_cnt cnt_sig
  idx_ex split_at le_or_gt' ex_add add_cancel_l app_nil' SP HC DO Res F0Inv base_compat fin0)

/-! Answer entries and paths. -/

/-- The answering vertex of an answer entry. -/
def ansV (e : (Bool × Nat) × Nat) : Bool × Nat := (!e.1.1, e.2)

theorem mkP_q (e : (Bool × Nat) × Nat) : e.1 ∈ vx (mkP e) := by
  cases e with
  | mk v j =>
    cases v with
    | mk b i =>
      cases b with
      | true => exact List.Mem.head _
      | false => exact List.Mem.tail _ (List.Mem.head _)

theorem mkP_a (e : (Bool × Nat) × Nat) : ansV e ∈ vx (mkP e) := by
  cases e with
  | mk v j =>
    cases v with
    | mk b i =>
      cases b with
      | true => exact List.Mem.tail _ (List.Mem.head _)
      | false => exact List.Mem.head _

theorem mem_pushQ : forall (q : List ((Bool × Nat) × Nat)) (nw : List (Nat × Nat)) (c : Nat × Nat),
    c ∈ pushQ q nw -> c ∈ nw \/ c ∈ pq q
  | [], _, _, h => Or.inl h
  | e :: q, nw, c, h => by
    cases mem_pushQ q (mkP e :: nw) c h with
    | inl h1 =>
      cases mem_cons_cases h1 with
      | inl x =>
        apply Or.inr
        rw [x]
        exact List.Mem.head _
      | inr x => exact Or.inl x
    | inr h2 => exact Or.inr (List.Mem.tail _ h2)

theorem pq_mem (e : (Bool × Nat) × Nat) : forall q : List ((Bool × Nat) × Nat), e ∈ q -> mkP e ∈ pq q
  | [], h => nomatch h
  | e' :: q, h => by
    cases mem_cons_cases h with
    | inl x =>
      rw [x]
      exact List.Mem.head _
    | inr h2 => exact List.Mem.tail _ (pq_mem e q h2)

theorem pq_pushQ : forall (q : List ((Bool × Nat) × Nat)) (nw : List (Nat × Nat)) (c : Nat × Nat),
    c ∈ pq q -> c ∈ pushQ q nw
  | [], _, _, h => nomatch h
  | e :: q, nw, c, h => by
    cases mem_cons_cases h with
    | inl x =>
      rw [x]
      exact mem_pushQ_nw (mkP e) q (mkP e :: nw) (List.Mem.head nw)
    | inr h2 => exact pq_pushQ q (mkP e :: nw) c h2

theorem pq_inv : forall (q : List ((Bool × Nat) × Nat)) (c : Nat × Nat), c ∈ pq q ->
    Exists fun e => e ∈ q /\ c = mkP e
  | [], _, h => nomatch h
  | e :: q, c, h => by
    cases mem_cons_cases h with
    | inl x => exact Exists.intro e (And.intro (List.Mem.head q) x)
    | inr h2 =>
      have ⟨e', he⟩ := pq_inv q c h2
      exact Exists.intro e' (And.intro (List.Mem.tail e he.1) he.2)

theorem len_pq : forall q : List ((Bool × Nat) × Nat), (pq q).length = q.length
  | [] => rfl
  | _ :: q => congrArg (fun n => n + 1) (len_pq q)

theorem mt_sub (Pg Hl : List Nat) (A B : List (Nat × Nat)) (h : Mt Pg Hl A) (hs : forall c, c ∈ B -> c ∈ A) :
    Mt Pg Hl B :=
  Mt.mk (fun c hc => h.rng c (hs c hc)) (compat_mono A A B B h.cons hs hs)

theorem two_succ (n : Nat) : n + n + 1 + 1 = (n + 1) + (n + 1) :=
  congrArg (fun k => k + 1) (Nat.succ_add n n).symm

theorem len_vtx : forall t : List (Nat × Nat), (vtx t).length = t.length + t.length
  | [] => rfl
  | _ :: t => by
    show (vtx t).length + 1 + 1 = (t.length + 1) + (t.length + 1)
    rw [len_vtx t]
    exact two_succ t.length

theorem arith4 (a b : Nat) : (b + b) + (a + a) = (a + b) + (a + b) := by
  rw [Nat.add_assoc a b (a + b), Nat.add_left_comm b a b, <- Nat.add_assoc a a (b + b), Nat.add_comm (a + a) (b + b)]

theorem mt_next (Pg Hl : List Nat) (x1 rest p : List (Nat × Nat)) (q : List ((Bool × Nat) × Nat))
    (hx : x1 = pq q ++ rest) (hM : Mt Pg Hl (x1 ++ p)) : Mt Pg Hl (rest ++ (pushQ q [] ++ p)) :=
  mt_sub Pg Hl _ _ hM (fun c hc => by
    rw [hx]
    cases mem_app c rest (pushQ q [] ++ p) hc with
    | inl h1 => exact mem_app_l c p _ (mem_app_r c rest (pq q) h1)
    | inr h2 =>
      cases mem_app c (pushQ q []) p h2 with
      | inl h3 =>
        cases mem_pushQ q [] c h3 with
        | inl h4 => exact nomatch h4
        | inr h5 => exact mem_app_l c p _ (mem_app_l c rest (pq q) h5)
      | inr h6 => exact mem_app_r c p _ h6)

theorem mono_false (v : Bool × Nat) (L L' : List (Nat × Nat)) (hs : forall c, c ∈ L -> c ∈ L')
    (h : matchedB v L' = false) : matchedB v L = false := by
  cases e : matchedB v L with
  | false => rfl
  | true =>
    rw [matchedB_mono v L L' e hs] at h
    exact Bool.noConfusion h

/-! Terms before the current one. -/

theorem pre_F1 (r P H : List (Nat × Nat)) (hH : Compat H H) (hr : forall c, c ∈ r -> c ∈ H)
    (hP : forall c, c ∈ P -> c ∈ H) (G1 : List (List (Nat × Nat))) (hG1 : forall u, u ∈ G1 -> consB P u = false)
    (u : List (Nat × Nat)) (hu : consB r u = false \/ diffP u r ∈ G1) : subB u H = false := by
  cases hu with
  | inl c1 => exact incons_notsub r u H hH hr c1
  | inr c2 =>
    have ⟨a, ha⟩ := consB_false P (diffP u r) (hG1 _ c2)
    have ⟨b, hb⟩ := ha.2
    exact notsub_of u H hH a b (mem_diffP r a u ha.1).1 (hP b hb.1) hb.2

theorem sub_lift (t0 r H : List (Nat × Nat)) (h : subB (diffP t0 r) H = false) : subB t0 H = false := by
  cases e : subB t0 H with
  | false => rfl
  | true =>
    rw [subB_true H (diffP t0 r) (fun a ha => subB_mem t0 H e a (mem_diffP r a t0 ha).1)] at h
    exact Bool.noConfusion h

theorem f0_app (r p : List (Nat × Nat)) (A B : List (List (Nat × Nat))) (hA : F0Inv r p A) (hB : F0Inv r p B) :
    F0Inv r p (A ++ B) := by
  intro u hu H' hc hr hp
  cases mem_app u A B hu with
  | inl h1 => exact hA u h1 H' hc hr hp
  | inr h2 => exact hB u h2 H' hc hr hp

theorem f0_mono (r p p' : List (Nat × Nat)) (hs : forall c, c ∈ p -> c ∈ p') (A : List (List (Nat × Nat)))
    (hA : F0Inv r p A) : F0Inv r p' A := by
  intro u hu H' hc hr hp
  exact hA u hu H' hc hr (fun c h => hp c (hs c h))

theorem f0_F1 (r p : List (Nat × Nat)) (F1 G1 : List (List (Nat × Nat)))
    (hG1 : forall u, u ∈ G1 -> consB p u = false) (h : forall u, u ∈ F1 -> consB r u = false \/ diffP u r ∈ G1) :
    F0Inv r p F1 := by
  intro u hu H' hc hr hp
  exact pre_F1 r p H' hc hr hp G1 hG1 u (h u hu)

theorem f0_t0 (r p' t0 : List (Nat × Nat)) (hm : forall v, v ∈ vtx (diffP t0 r) -> matchedB v p' = true)
    (hs : subB (diffP t0 r) p' = false) : F0Inv r p' [t0] := by
  intro u hu H' hc hr hp
  cases mem_cons_cases hu with
  | inr h2 => exact nomatch h2
  | inl e =>
    rw [e]
    exact sub_lift t0 r H' (matched_notsub (diffP t0 r) p' H' hc hp hm hs)

/-! Hybrids. -/

theorem in_SPR (r p S : List (Nat × Nat)) (c : Nat × Nat) (h : c ∈ r \/ c ∈ p \/ c ∈ S) : c ∈ S ++ (p ++ r) := by
  cases h with
  | inl h1 => exact mem_app_r c _ S (mem_app_r c r p h1)
  | inr h2 =>
    cases h2 with
    | inl h3 => exact mem_app_r c _ S (mem_app_l c r p h3)
    | inr h4 => exact mem_app_l c _ S h4

theorem hc_compat (Pg Hl : List Nat) (r p S : List (Nat × Nat)) (FV : List (Bool × Nat)) (H : List (Nat × Nat))
    (hS : SP r p S) (hH : HC Pg Hl r p S FV H) : Compat H H :=
  fun a ha b hb => hS.2.1 a (in_SPR r p S a (hH.1 a ha)) b (in_SPR r p S b (hH.1 b hb))

theorem t0_sub (r p t0 H : List (Nat × Nat)) (hr : forall c, c ∈ r -> c ∈ H) (hp : forall c, c ∈ p -> c ∈ H)
    (hs : forall c, c ∈ selMask 2 t0 (mkM r p t0) -> c ∈ H) : subB t0 H = true :=
  subB_true H t0 (fun a ha => by
    cases e1 : memP a r with
    | true => exact hr a (memP_mem a r e1)
    | false =>
      cases e2 : memP a p with
      | true => exact hp a (memP_mem a p e2)
      | false => exact hs a (sig_mem r p t0 a ha (memP_false a r e1) (memP_false a p e2)))

theorem ansV_free (Pg Hl : List Nat) (vs : List (Bool × Nat)) (p : List (Nat × Nat)) (e : (Bool × Nat) × Nat)
    (he : AnsOk Pg Hl vs p e) : InU Pg Hl (ansV e) /\ matchedB (ansV e) p = false := by
  cases e with
  | mk v j =>
    cases v with
    | mk b i =>
      cases b with
      | true =>
        have h := he.2.2.1 rfl
        exact And.intro (And.intro (fun x => Bool.noConfusion x) (fun _ => h.1)) h.2
      | false =>
        have h := he.2.2.2 rfl
        exact And.intro (And.intro (fun _ => h.1) (fun x => Bool.noConfusion x)) h.2

/-- Every answering vertex can be named from the candidate list. -/
theorem ans_avail (Pg Hl : List Nat) (r p S sg P' : List (Nat × Nat)) (FV : List (Bool × Nat)) (H : List (Nat × Nat))
    (hU : forall v, InU Pg Hl v -> matchedB v r = false) (hH : HC Pg Hl r p S FV H)
    (hS : forall c, c ∈ S -> c ∈ sg \/ forall v, v ∈ vx c -> matchedB v P' = false)
    (vs : List (Bool × Nat)) (e : (Bool × Nat) × Nat) (he : AnsOk Pg Hl vs p e) (hP' : matchedB (ansV e) P' = true) :
    Exists fun c => c ∈ vtx sg ++ FV /\ c.2 = e.2 := by
  have hf := ansV_free Pg Hl vs p e he
  cases em : matchedB (ansV e) H with
  | false =>
    have ⟨c, hc⟩ := hH.2.2.2.2 (ansV e) hf.1 em
    exact Exists.intro c (And.intro (mem_app_r c FV (vtx sg) hc.1) hc.2)
  | true =>
    have ⟨c, hc⟩ := matched_ex (ansV e) H em
    cases hH.1 c hc.1 with
    | inl h1 =>
      have t := hU (ansV e) hf.1
      rw [matched_of (ansV e) c r h1 hc.2] at t
      exact Bool.noConfusion t
    | inr h2 =>
      cases h2 with
      | inl h3 =>
        have t := hf.2
        rw [matched_of (ansV e) c p h3 hc.2] at t
        exact Bool.noConfusion t
      | inr h4 =>
        cases hS c h4 with
        | inl h5 => exact Exists.intro (ansV e) (And.intro (mem_app_l _ FV (vtx sg) (vtx_of sg c h5 (ansV e) hc.2)) rfl)
        | inr h6 =>
          have t := h6 (ansV e) hc.2
          rw [hP'] at t
          exact Bool.noConfusion t

/-- The number of answers is bounded by the free query vertices. -/
theorem qlen (C vs : List (Bool × Nat)) (p : List (Nat × Nat)) (q : List ((Bool × Nat) × Nat)) (ans : List Nat)
    (hrp : rp C vs p [] (ans ++ []) (0 + q.length) = (pushQ q [], [], 0)) : q.length <= cntF p vs := by
  have h := rp_cnt C p vs [] (ans ++ []) (0 + q.length)
  rw [hrp] at h
  exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add q.length).symm) (Nat.le_trans h (Nat.le_of_eq (Nat.zero_add _)))

theorem q_pos (p tau : List (Nat × Nat)) (hc : consB p tau = true) (q : List ((Bool × Nat) × Nat))
    (hm : forall v, v ∈ vtx tau -> matchedB v (pushQ q [] ++ p) = true) (hs : subB tau (pushQ q [] ++ p) = false) :
    1 <= q.length := by
  cases q with
  | cons e q' => exact Nat.succ_le_succ (Nat.zero_le _)
  | nil =>
    cases end_inc tau p (fun v hv => mat_of_matchedB v p (hm v hv)) hs with
    | intro a ha =>
      have ⟨b, hb⟩ := ha.2
      exact absurd (consB_true p tau hc a ha.1 b hb.1) hb.2

theorem r_notin_q (Pg Hl : List Nat) (r p : List (Nat × Nat)) (hU : forall v, InU Pg Hl v -> matchedB v r = false)
    (vs : List (Bool × Nat)) (q : List ((Bool × Nat) × Nat)) (hq : forall e, e ∈ q -> AnsOk Pg Hl vs p e)
    (c : Nat × Nat) (hc : c ∈ r) : Not (c ∈ pushQ q []) := fun h => by
  cases mem_pushQ q [] c h with
  | inl h1 => exact nomatch h1
  | inr h2 =>
    have ⟨e, he⟩ := pq_inv q c h2
    have t := hU (ansV e) (ansV_free Pg Hl vs p e (hq e he.1)).1
    have hv : ansV e ∈ vx c := by
      rw [he.2]
      exact mkP_a e
    rw [matched_of (ansV e) c r hc hv] at t
    exact Bool.noConfusion t

/-- The decoder output after the last processed term. -/
theorem out_a (Pg Hl : List Nat) (r p sg H N : List (Nat × Nat)) (FV : List (Bool × Nat))
    (hU : forall v, InU Pg Hl v -> matchedB v r = false) (hH : HC Pg Hl r p sg FV H)
    (hpr : forall d, d ∈ p -> d.1 ∈ Pg /\ d.2 ∈ Hl) (hsg : forall c, c ∈ sg -> Not (c ∈ r))
    (hN : forall c, c ∈ r -> Not (c ∈ N)) :
    (forall c, c ∈ diffP (N ++ diffP H sg) (N ++ p) -> c ∈ r) /\
    (forall c, c ∈ r -> c ∈ diffP (N ++ diffP H sg) (N ++ p)) := by
  refine And.intro (fun c hc => ?_) (fun c hc => ?_)
  · have m := mem_diffP (N ++ p) c (N ++ diffP H sg) hc
    cases mem_app c N (diffP H sg) m.1 with
    | inl h1 => exact absurd (mem_app_l c p N h1) m.2
    | inr h2 =>
      have m2 := mem_diffP sg c H h2
      cases hH.1 c m2.1 with
      | inl h3 => exact h3
      | inr h4 =>
        cases h4 with
        | inl h5 => exact absurd (mem_app_r c p N h5) m.2
        | inr h6 => exact absurd h6 m2.2
  · have hn : Not (c ∈ N ++ p) := fun h => by
      cases mem_app c N p h with
      | inl h1 => exact hN c hc h1
      | inr h2 => exact r_notin Pg Hl r hU c hc p hpr h2
    exact diffP_mem (N ++ p) c hn (N ++ diffP H sg)
      (mem_app_r c _ N (diffP_mem sg c (fun h => hsg c h hc) H (hH.2.1 c hc)))

/-- The next hybrid. -/
theorem hc_next (Pg Hl : List Nat) (r p S' sg H N : List (Nat × Nat)) (FV : List (Bool × Nat))
    (hH : HC Pg Hl r p (sg ++ S') FV H)
    (hsgr : forall c, c ∈ sg -> Not (c ∈ r)) (hsgp : forall c, c ∈ sg -> Not (c ∈ p))
    (hsgv : forall c, c ∈ sg -> forall v, v ∈ vx c -> matchedB v (N ++ p) = true)
    (hS' : forall c, c ∈ S' -> forall v, v ∈ vx c -> matchedB v (N ++ p) = false) :
    HC Pg Hl r (N ++ p) S' FV (N ++ diffP H sg) := by
  have h3 : forall c, c ∈ N ++ p -> c ∈ N ++ diffP H sg := by
    intro c hc
    cases mem_app c N p hc with
    | inl h1 => exact mem_app_l c _ N h1
    | inr h2 => exact mem_app_r c _ N (diffP_mem sg c (fun h => hsgp c h h2) H (hH.2.2.1 c h2))
  refine And.intro ?_ (And.intro ?_ (And.intro h3 (And.intro ?_ ?_)))
  · intro c hc
    cases mem_app c N (diffP H sg) hc with
    | inl h1 => exact Or.inr (Or.inl (mem_app_l c p N h1))
    | inr h2 =>
      have m := mem_diffP sg c H h2
      cases hH.1 c m.1 with
      | inl q1 => exact Or.inl q1
      | inr q2 =>
        cases q2 with
        | inl q3 => exact Or.inr (Or.inl (mem_app_r c p N q3))
        | inr q4 =>
          cases mem_app c sg S' q4 with
          | inl q5 => exact absurd q5 m.2
          | inr q6 => exact Or.inr (Or.inr q6)
  · intro c hc
    exact mem_app_r c _ N (diffP_mem sg c (fun h => hsgr c h hc) H (hH.2.1 c hc))
  · intro c hc
    have hn : Not (c ∈ sg) := fun h => by
      have t := hS' c hc (true, c.1) (List.Mem.head _)
      rw [hsgv c h (true, c.1) (List.Mem.head _)] at t
      exact Bool.noConfusion t
    exact mem_app_r c _ N (diffP_mem sg c hn H (hH.2.2.2.1 c (mem_app_r c S' sg hc)))
  · intro v hv hm
    have hmH : matchedB v H = false := by
      cases em : matchedB v H with
      | false => rfl
      | true =>
        have ⟨c, hc⟩ := matched_ex v H em
        cases ec : memP c sg with
        | true =>
          have t := matchedB_mono v (N ++ p) (N ++ diffP H sg) (hsgv c (memP_mem c sg ec) v hc.2) h3
          rw [hm] at t
          exact Bool.noConfusion t
        | false =>
          have t := matched_of v c (N ++ diffP H sg) (mem_app_r c _ N (diffP_mem sg c (memP_false c sg ec) H hc.1)) hc.2
          rw [hm] at t
          exact Bool.noConfusion t
    exact hH.2.2.2.2 v hv hmH

/-- The new pairs of the current term followed by later new pairs. -/
theorem sp_app (r p sg S' : List (Nat × Nat))
    (g1 : forall c, c ∈ sg -> forall v, v ∈ vx c -> matchedB v p = false /\ matchedB v r = false)
    (g2 : Compat sg sg) (g3 : Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) sg)
    (g4 : forall a, a ∈ sg -> forall b, b ∈ p -> Cons a b) (g5 : forall a, a ∈ sg -> forall b, b ∈ r -> Cons a b)
    (s1 : forall c, c ∈ S' -> forall v, v ∈ vx c -> matchedB v p = false /\ matchedB v r = false)
    (s2 : Compat (S' ++ (p ++ r)) (S' ++ (p ++ r))) (s3 : Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) S')
    (x1 : forall a, a ∈ sg -> forall b, b ∈ S' -> Cons a b)
    (x2 : forall a, a ∈ sg -> forall b, b ∈ S' -> Not (a.1 = b.1)) : SP r p (sg ++ S') := by
  have hT : forall a, a ∈ sg -> forall b, b ∈ S' ++ (p ++ r) -> Cons a b := by
    intro a ha b hb
    cases mem_app b S' (p ++ r) hb with
    | inl h1 => exact x1 a ha b h1
    | inr h2 =>
      cases mem_app b p r h2 with
      | inl h3 => exact g4 a ha b h3
      | inr h4 => exact g5 a ha b h4
  have hmem : forall c, c ∈ (sg ++ S') ++ (p ++ r) -> c ∈ sg \/ c ∈ S' ++ (p ++ r) := by
    intro c hc
    cases mem_app c (sg ++ S') (p ++ r) hc with
    | inl h1 =>
      cases mem_app c sg S' h1 with
      | inl h2 => exact Or.inl h2
      | inr h3 => exact Or.inr (mem_app_l c _ S' h3)
    | inr h4 => exact Or.inr (mem_app_r c _ S' h4)
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro c hc
    cases mem_app c sg S' hc with
    | inl h1 => exact g1 c h1
    | inr h2 => exact s1 c h2
  · intro a ha b hb
    cases hmem a ha with
    | inl a1 =>
      cases hmem b hb with
      | inl b1 => exact g2 a a1 b b1
      | inr b2 => exact hT a a1 b b2
    | inr a2 =>
      cases hmem b hb with
      | inl b1 => exact cons_symm b a (hT b b1 a a2)
      | inr b2 => exact s2 a a2 b b2
  · exact pw_app (fun a c : Nat × Nat => Not (a.1 = c.1)) sg S' g3 s3 x2

/-- Unfolding the decoder on a nonempty mask list. -/
theorem dec_cons_eq (F : List (List (Nat × Nat))) (FV : List (Bool × Nat)) (mk : List Nat) (masks : List (List Nat))
    (H p : List (Nat × Nat)) (ans : List Nat) (b : Nat) :
    dec F FV (mk :: masks) H p ans b =
      (match firstSub H F with
       | none => []
       | some t0 =>
         dec F FV masks
          ((rp (vtx (selMask 2 t0 mk) ++ FV) (vtx (diffP t0 (selMask 0 t0 mk))) p [] ans b).1 ++ diffP H (selMask 2 t0 mk))
          ((rp (vtx (selMask 2 t0 mk) ++ FV) (vtx (diffP t0 (selMask 0 t0 mk))) p [] ans b).1 ++ p)
          (rp (vtx (selMask 2 t0 mk) ++ FV) (vtx (diffP t0 (selMask 0 t0 mk))) p [] ans b).2.1
          (rp (vtx (selMask 2 t0 mk) ++ FV) (vtx (diffP t0 (selMask 0 t0 mk))) p [] ans b).2.2) := rfl

theorem res_unfold (Pg Hl : List Nat) (r : List (Nat × Nat)) (F : List (List (Nat × Nat)))
    (w : Nat) (p : List (Nat × Nat)) (b : Nat) (h : Res Pg Hl r F w p b) :
    Exists fun S : List (Nat × Nat) => (forall c, c ∈ S -> Exists fun t => t ∈ F /\ c ∈ t) /\ SP r p S /\
      forall FV H, HC Pg Hl r p S FV H -> DO F FV r w p S b H := h

theorem do_unfold (F : List (List (Nat × Nat))) (FV : List (Bool × Nat)) (r : List (Nat × Nat)) (w : Nat)
    (p S : List (Nat × Nat)) (b : Nat) (H : List (Nat × Nat)) (h : DO F FV r w p S b H) :
    Exists fun masks : List (List Nat) => Exists fun ans : List Nat =>
      ans.length = b /\ masks.length <= b /\ b <= S.length + S.length /\
      (forall a, a ∈ ans -> a < w + w + FV.length) /\ (forall mk, mk ∈ masks -> mk.length <= w /\ forall c, c ∈ mk -> c < 3) /\
      (forall c, c ∈ dec F FV masks H p ans b -> c ∈ r) /\ (forall c, c ∈ r -> c ∈ dec F FV masks H p ans b) := h

/-- One step of the decoder on a code whose first mask is the mask of t0. -/
theorem dec_step (F : List (List (Nat × Nat))) (FV : List (Bool × Nat)) (r p t0 H : List (Nat × Nat))
    (masks : List (List Nat)) (ans : List Nat) (b : Nat) (h : firstSub H F = some t0) :
    dec F FV (mkM r p t0 :: masks) H p ans b =
      dec F FV masks
        ((rp (vtx (selMask 2 t0 (mkM r p t0)) ++ FV) (vtx (diffP t0 r)) p [] ans b).1 ++ diffP H (selMask 2 t0 (mkM r p t0)))
        ((rp (vtx (selMask 2 t0 (mkM r p t0)) ++ FV) (vtx (diffP t0 r)) p [] ans b).1 ++ p)
        (rp (vtx (selMask 2 t0 (mkM r p t0)) ++ FV) (vtx (diffP t0 r)) p [] ans b).2.1
        (rp (vtx (selMask 2 t0 (mkM r p t0)) ++ FV) (vtx (diffP t0 r)) p [] ans b).2.2 := by
  rw [<- tau_eq r p t0, dec_cons_eq, h]

/-! The induction along the branch. -/

def Goal (Pg Hl : List Nat) (r : List (Nat × Nat)) (F : List (List (Nat × Nat))) (w n : Nat) : Prop :=
  forall (F' F0 : List (List (Nat × Nat))) (p : List (Nat × Nat)) (x : List (Nat × Nat) × Bool) (b : Nat),
    F'.length <= n -> F = F0 ++ F' -> F0Inv r p F0 -> x ∈ brs (ct Pg Hl (rmap r F') p) ->
    Mt Pg Hl (x.1 ++ p) -> b <= x.1.length -> Res Pg Hl r F w p b

theorem core (Pg Hl : List Nat) (r : List (Nat × Nat)) (F : List (List (Nat × Nat))) (w : Nat)
    (hr : Compat r r) (hU : forall v, InU Pg Hl v -> matchedB v r = false)
    (hF : forall t, t ∈ F -> Compat t t /\ Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w)
    (n : Nat) (IH : forall k, k + 1 <= n -> Goal Pg Hl r F w k) : Goal Pg Hl r F w n := by
  intro F' F0 p x b hn hFe h0 hx hM hb
  cases b with
  | zero => exact fin0 Pg Hl r F w p x.1 hr hU hM
  | succ b0 =>
    cases ct_seg Pg Hl (rmap r F') p x hx with
    | inl h1 =>
      rw [h1.1] at hb
      exact absurd hb (Nat.not_succ_le_zero b0)
    | inr h2 =>
      have ⟨G1, tau, G2, hG, hG1, hct, hxq⟩ := h2
      have ⟨F1, t0, F2, hF'e, hcr, htau, hG2, hF1c⟩ := rmap_split r F' G1 G2 tau hG
      subst hF'e
      subst htau
      subst hG2
      -- facts about t0 and its new pairs
      have ht0F : t0 ∈ F := by
        rw [hFe]
        exact mem_app_r t0 _ F0 (mem_app_r t0 (t0 :: F2) F1 (List.Mem.head F2))
      have hFt := hF t0 ht0F
      have hpRng : forall d, d ∈ p -> d.1 ∈ Pg /\ d.2 ∈ Hl := fun d hd => hM.rng d (mem_app_r d p x.1 hd)
      have hpr : Compat (p ++ r) (p ++ r) := base_compat Pg Hl r p x.1 hr hU hM
      have hsgr : forall c, c ∈ selMask 2 t0 (mkM r p t0) -> Not (c ∈ r) :=
        fun c hc => memP_false c r (sig_char r p t0 c hc).2.1
      have hsgp : forall c, c ∈ selMask 2 t0 (mkM r p t0) -> Not (c ∈ p) :=
        fun c hc => memP_false c p (sig_char r p t0 c hc).2.2
      have hsgtau : forall c, c ∈ selMask 2 t0 (mkM r p t0) -> c ∈ diffP t0 r :=
        fun c hc => diffP_mem r c (hsgr c hc) t0 (sig_char r p t0 c hc).1
      have g4 : forall a, a ∈ selMask 2 t0 (mkM r p t0) -> forall b, b ∈ p -> Cons a b :=
        fun a ha b hb => consB_true p (diffP t0 r) hct a (hsgtau a ha) b hb
      have g5 : forall a, a ∈ selMask 2 t0 (mkM r p t0) -> forall b, b ∈ r -> Cons a b :=
        fun a ha b hb => consB_true r t0 hcr a (sig_char r p t0 a ha).1 b hb
      have g1 : forall c, c ∈ selMask 2 t0 (mkM r p t0) -> forall v, v ∈ vx c ->
          matchedB v p = false /\ matchedB v r = false :=
        fun c hc v hv => And.intro (free_of_cons c p (fun b hb => g4 c hc b hb) (hsgp c hc) v hv)
          (free_of_cons c r (fun b hb => g5 c hc b hb) (hsgr c hc) v hv)
      have g2 : Compat (selMask 2 t0 (mkM r p t0)) (selMask 2 t0 (mkM r p t0)) :=
        compat_mono t0 t0 _ _ hFt.1 (fun c hc => mem_selMask 2 c t0 _ hc) (fun c hc => mem_selMask 2 c t0 _ hc)
      have g3 : Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) (selMask 2 t0 (mkM r p t0)) :=
        pw_sel _ 2 t0 _ hFt.2.1
      have hsgF : forall c, c ∈ selMask 2 t0 (mkM r p t0) -> Exists fun t => t ∈ F /\ c ∈ t :=
        fun c hc => Exists.intro t0 (And.intro ht0F (sig_char r p t0 c hc).1)
      have hsgw : (selMask 2 t0 (mkM r p t0)).length <= w := Nat.le_trans (len_sel 2 t0 _) hFt.2.2
      have hlenC : forall FV : List (Bool × Nat), (vtx (selMask 2 t0 (mkM r p t0)) ++ FV).length <= w + w + FV.length := by
        intro FV
        rw [len_app, len_vtx]
        exact Nat.add_le_add_right (Nat.add_le_add hsgw hsgw) FV.length
      have hF01 : F0Inv r p (F0 ++ F1) := f0_app r p F0 F1 h0 (f0_F1 r p F1 G1 hG1 hF1c)
      have hmk : forall m, m ∈ [mkM r p t0] -> m.length <= w /\ forall c, c ∈ m -> c < 3 := by
        intro m hm
        cases mem_cons_cases hm with
        | inr h => exact nomatch h
        | inl e =>
          rw [e]
          refine And.intro ?_ (mkM_lt r p t0)
          rw [len_mkM]
          exact hFt.2.2
      have hfsH : forall H, Compat H H -> (forall c, c ∈ r -> c ∈ H) -> (forall c, c ∈ p -> c ∈ H) ->
          subB t0 H = true -> firstSub H F = some t0 := by
        intro H hHc hrH hpH hsub
        rw [hFe, app_assoc' F0 F1 (t0 :: F2)]
        exact firstSub_eq H t0 hsub F2 (F0 ++ F1) (fun u hu => hF01 u hu H hHc hrH hpH)
      -- the replay of the query part
      have ⟨q, rest, hx1, hcase, hans, hmatch, hfull, hpart⟩ :=
        qv_rp Pg Hl (fun p' => ct Pg Hl (rmap r F2) p') (diffP t0 r)
          (vtx (diffP t0 r)) p [] x hxq
      have hsgv : forall c, c ∈ selMask 2 t0 (mkM r p t0) -> forall v, v ∈ vx c ->
          matchedB v (pushQ q [] ++ p) = true :=
        fun c hc v hv => hmatch v (vtx_of (diffP t0 r) c (hsgtau c hc) v hv)
      have hP'f : forall e, e ∈ q -> matchedB (ansV e) (pushQ q [] ++ p) = true :=
        fun e he => matched_of (ansV e) (mkP e) _ (mem_app_l _ p _ (pq_pushQ q [] (mkP e) (pq_mem e q he))) (mkP_a e)
      cases le_or_gt' (b0 + 1) q.length with
      | inl hle =>
        -- the budget ends inside the current term
        have ⟨q1, q2, hq12, hl1⟩ := split_at (b0 + 1) q hle
        have hans1 : forall e, e ∈ q1 -> AnsOk Pg Hl (vtx (diffP t0 r)) p e := by
          intro e he
          have he' : e ∈ q := by
            rw [hq12]
            exact mem_app_l e q2 q1 he
          exact hans e he'
        have hspa := sp_app r p (selMask 2 t0 (mkM r p t0)) [] g1 g2 g3 g4 g5 (fun c hc => nomatch hc) hpr True.intro
          (fun _ _ _ hb => nomatch hb) (fun _ _ _ hb => nomatch hb)
        rw [app_nil'] at hspa
        refine Exists.intro (selMask 2 t0 (mkM r p t0)) (And.intro hsgF (And.intro hspa (fun FV H hH => ?_)))
        have hHc := hc_compat Pg Hl r p _ FV H hspa hH
        have hfs := hfsH H hHc hH.2.1 hH.2.2.1 (t0_sub r p t0 H hH.2.1 hH.2.2.1 hH.2.2.2.1)
        have hS : forall c, c ∈ selMask 2 t0 (mkM r p t0) -> c ∈ selMask 2 t0 (mkM r p t0) \/
            forall v, v ∈ vx c -> matchedB v (pushQ q [] ++ p) = false := fun c hc => Or.inl hc
        have ⟨ansQ, hIdxQ, _, _⟩ := idx_ex (vtx (selMask 2 t0 (mkM r p t0)) ++ FV) q
          (fun e he => ans_avail Pg Hl r p _ _ _ FV H hU hH hS (vtx (diffP t0 r)) e (hans e he) (hP'f e he))
        have hqcnt := qlen _ _ p q ansQ (hfull _ ansQ [] 0 hIdxQ)
        have ⟨ans1, hIdx1, hlen1, hb1⟩ := idx_ex (vtx (selMask 2 t0 (mkM r p t0)) ++ FV) q1
          (fun e he => by
            have he' : e ∈ q := by
              rw [hq12]
              exact mem_app_l e q2 q1 he
            exact ans_avail Pg Hl r p _ _ _ FV H hU hH hS (vtx (diffP t0 r)) e (hans e he') (hP'f e he'))
        have hd : dec F FV [mkM r p t0] H p (ans1 ++ []) (b0 + 1) =
            diffP (pushQ q1 [] ++ diffP H (selMask 2 t0 (mkM r p t0))) (pushQ q1 [] ++ p) := by
          rw [dec_step F FV r p t0 H [] (ans1 ++ []) (b0 + 1) hfs, <- hl1, hpart _ q1 q2 ans1 [] hq12 hIdx1]
          rfl
        have hout := out_a Pg Hl r p _ H (pushQ q1 []) FV hU hH hpRng hsgr
          (r_notin_q Pg Hl r p hU (vtx (diffP t0 r)) q1 hans1)
        have hq1q : q1.length <= q.length := by
          rw [hq12, len_app]
          exact Nat.le_add_right _ _
        refine Exists.intro [mkM r p t0] (Exists.intro (ans1 ++ []) (And.intro ?_ (And.intro ?_ (And.intro ?_
          (And.intro ?_ (And.intro hmk (And.intro ?_ ?_)))))))
        · rw [app_nil', hlen1, hl1]
        · exact Nat.succ_le_succ (Nat.zero_le b0)
        · exact Nat.le_trans (Nat.le_of_eq hl1.symm) (Nat.le_trans hq1q (Nat.le_trans hqcnt (cnt_sig r p t0)))
        · intro a ha
          cases mem_app a ans1 [] ha with
          | inl h => exact Nat.lt_of_lt_of_le (hb1 a h) (hlenC FV)
          | inr h => exact nomatch h
        · intro c hc
          rw [hd] at hc
          exact hout.1 c hc
        · intro c hc
          rw [hd]
          exact hout.2 c hc
      | inr hgt =>
        cases hcase with
        | inl hleaf =>
          have e1 : x.1.length = q.length := by
            rw [hx1, hleaf.2.1, app_nil', len_pq]
          rw [e1] at hb
          exact absurd (Nat.lt_of_lt_of_le hgt hb) (Nat.lt_irrefl _)
        | inr hcont =>
          have ⟨b', hbb⟩ := ex_add q.length (b0 + 1) (Nat.le_of_lt hgt)
          have e1 : x.1.length = q.length + rest.length := by
            rw [hx1, len_app, len_pq]
          have hlen' : b' <= rest.length := by
            apply add_cancel_l q.length
            rw [Nat.add_comm q.length b', <- hbb, <- e1]
            exact hb
          have hnF2 : F2.length + 1 <= n := by
            refine Nat.le_trans ?_ hn
            rw [len_app]
            exact Nat.le_add_left _ _
          have hFe' : F = ((F0 ++ F1) ++ [t0]) ++ F2 := by
            rw [hFe, <- app_assoc' (F0 ++ F1) [t0] F2, <- app_assoc' F0 F1 ([t0] ++ F2)]
            rfl
          have hpp' : forall c, c ∈ p -> c ∈ pushQ q [] ++ p := fun c h => mem_app_r c p _ h
          have hf0' : F0Inv r (pushQ q [] ++ p) ((F0 ++ F1) ++ [t0]) :=
            f0_app r _ (F0 ++ F1) [t0] (f0_mono r p _ hpp' (F0 ++ F1) hF01) (f0_t0 r _ t0 hmatch hcont.1)
          have ⟨S', hSF', hSP', hDO'⟩ := res_unfold Pg Hl r F w _ b' <| IH F2.length hnF2 F2 ((F0 ++ F1) ++ [t0]) (pushQ q [] ++ p) (rest, x.2) b'
            (Nat.le_refl _) hFe' hf0' hcont.2 (mt_next Pg Hl x.1 rest p q hx1 hM) hlen'
          have hS'free : forall c, c ∈ S' -> forall v, v ∈ vx c -> matchedB v (pushQ q [] ++ p) = false :=
            fun c hc v hv => (hSP'.1 c hc v hv).1
          have hsub3 : forall c, c ∈ S' ++ (p ++ r) -> c ∈ S' ++ ((pushQ q [] ++ p) ++ r) := by
            intro c hc
            cases mem_app c S' (p ++ r) hc with
            | inl h1 => exact mem_app_l c _ S' h1
            | inr h2 =>
              cases mem_app c p r h2 with
              | inl h3 => exact mem_app_r c _ S' (mem_app_l c r _ (hpp' c h3))
              | inr h4 => exact mem_app_r c _ S' (mem_app_r c r _ h4)
          have hspa := sp_app r p (selMask 2 t0 (mkM r p t0)) S' g1 g2 g3 g4 g5
            (fun c hc v hv => And.intro (mono_false v p _ hpp' (hSP'.1 c hc v hv).1) (hSP'.1 c hc v hv).2)
            (compat_mono _ _ _ _ hSP'.2.1 hsub3 hsub3) hSP'.2.2
            (fun a ha b hb => cons_disj a b _ (hsgv a ha) (hS'free b hb))
            (fun a ha b hb => pig_ne a b _ (hsgv a ha) (hS'free b hb))
          have hSF : forall c, c ∈ selMask 2 t0 (mkM r p t0) ++ S' -> Exists fun t => t ∈ F /\ c ∈ t := by
            intro c hc
            cases mem_app c _ S' hc with
            | inl h1 => exact hsgF c h1
            | inr h2 => exact hSF' c h2
          refine Exists.intro (selMask 2 t0 (mkM r p t0) ++ S') (And.intro hSF (And.intro hspa (fun FV H hH => ?_)))
          have hHc := hc_compat Pg Hl r p _ FV H hspa hH
          have hfs := hfsH H hHc hH.2.1 hH.2.2.1
            (t0_sub r p t0 H hH.2.1 hH.2.2.1 (fun c hc => hH.2.2.2.1 c (mem_app_l c S' _ hc)))
          have hHC' := hc_next Pg Hl r p S' _ H (pushQ q []) FV hH hsgr hsgp hsgv hS'free
          have ⟨masks', ans', hl', hml', hbd', hab', hmk', hd1', hd2'⟩ :=
            do_unfold F FV r w _ S' b' _ (hDO' FV _ hHC')
          have hS : forall c, c ∈ selMask 2 t0 (mkM r p t0) ++ S' -> c ∈ selMask 2 t0 (mkM r p t0) \/
              forall v, v ∈ vx c -> matchedB v (pushQ q [] ++ p) = false := by
            intro c hc
            cases mem_app c _ S' hc with
            | inl h1 => exact Or.inl h1
            | inr h2 => exact Or.inr (hS'free c h2)
          have ⟨ansQ, hIdxQ, hlenQ, hbQ⟩ := idx_ex (vtx (selMask 2 t0 (mkM r p t0)) ++ FV) q
            (fun e he => ans_avail Pg Hl r p _ _ _ FV H hU hH hS (vtx (diffP t0 r)) e (hans e he) (hP'f e he))
          have hqcnt := qlen _ _ p q ansQ (hfull _ ansQ [] 0 hIdxQ)
          have hd : dec F FV (mkM r p t0 :: masks') H p (ansQ ++ ans') (b0 + 1) =
              dec F FV masks' (pushQ q [] ++ diffP H (selMask 2 t0 (mkM r p t0))) (pushQ q [] ++ p) ans' b' := by
            rw [dec_step F FV r p t0 H masks' (ansQ ++ ans') (b0 + 1) hfs, hbb, hfull _ ansQ ans' b' hIdxQ]
          refine Exists.intro (mkM r p t0 :: masks') (Exists.intro (ansQ ++ ans') (And.intro ?_ (And.intro ?_
            (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
          · rw [hbb, len_app, hlenQ, hl']
            exact Nat.add_comm _ _
          · rw [hbb]
            exact Nat.add_le_add hml' (q_pos p (diffP t0 r) hct q hmatch hcont.1)
          · rw [hbb, len_app, <- arith4]
            exact Nat.add_le_add hbd' (Nat.le_trans hqcnt (cnt_sig r p t0))
          · intro a ha
            cases mem_app a ansQ ans' ha with
            | inl h => exact Nat.lt_of_lt_of_le (hbQ a h) (hlenC FV)
            | inr h => exact hab' a h
          · intro m hm
            cases mem_cons_cases hm with
            | inl e => exact hmk m (by rw [e]; exact List.Mem.head _)
            | inr h => exact hmk' m h
          · intro c hc
            rw [hd] at hc
            exact hd1' c hc
          · intro c hc
            rw [hd]
            exact hd2' c hc

theorem goal_le (Pg Hl : List Nat) (r : List (Nat × Nat)) (F : List (List (Nat × Nat))) (w : Nat)
    (k n : Nat) (hk : k <= n) (h : Goal Pg Hl r F w n) : Goal Pg Hl r F w k := by
  intro F' F0 p x b hl
  exact h F' F0 p x b (Nat.le_trans hl hk)

theorem goal_all (Pg Hl : List Nat) (r : List (Nat × Nat)) (F : List (List (Nat × Nat))) (w : Nat)
    (hr : Compat r r) (hU : forall v, InU Pg Hl v -> matchedB v r = false)
    (hF : forall t, t ∈ F -> Compat t t /\ Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w) :
    forall n, Goal Pg Hl r F w n
  | 0 => core Pg Hl r F w hr hU hF 0 (fun k hk => absurd hk (Nat.not_succ_le_zero k))
  | n + 1 => core Pg Hl r F w hr hU hF (n + 1)
      (fun k hk => goal_le Pg Hl r F w k n (Nat.le_of_succ_le_succ hk) (goal_all Pg Hl r F w hr hU hF n))

/-- Existence of a code: along a branch of the canonical tree of rmap r F from the empty path,
    every budget up to the branch length has a set of new pairs and codes decoding back to r. -/
theorem exists_code (Pg Hl : List Nat) (r : List (Nat × Nat)) (F : List (List (Nat × Nat)))
    (w : Nat) (hr : Compat r r) (hU : forall v, InU Pg Hl v -> matchedB v r = false)
    (hF : forall t, t ∈ F -> Compat t t /\ Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w)
    (x : List (Nat × Nat) × Bool) (hx : x ∈ brs (ct Pg Hl (rmap r F) [])) (hM : Mt Pg Hl (x.1 ++ []))
    (b : Nat) (hb : b <= x.1.length) : Res Pg Hl r F w [] b :=
  goal_all Pg Hl r F w hr hU hF F.length F [] [] x b (Nat.le_refl _) rfl
    (fun _ hu => nomatch hu) hx hM hb

end Found.Pnp150

#print axioms Found.Pnp150.mkP_q
#print axioms Found.Pnp150.mkP_a
#print axioms Found.Pnp150.mem_pushQ
#print axioms Found.Pnp150.pq_mem
#print axioms Found.Pnp150.pq_pushQ
#print axioms Found.Pnp150.pq_inv
#print axioms Found.Pnp150.len_pq
#print axioms Found.Pnp150.mt_sub
#print axioms Found.Pnp150.two_succ
#print axioms Found.Pnp150.len_vtx
#print axioms Found.Pnp150.arith4
#print axioms Found.Pnp150.mt_next
#print axioms Found.Pnp150.mono_false
#print axioms Found.Pnp150.pre_F1
#print axioms Found.Pnp150.sub_lift
#print axioms Found.Pnp150.f0_app
#print axioms Found.Pnp150.f0_mono
#print axioms Found.Pnp150.f0_F1
#print axioms Found.Pnp150.f0_t0
#print axioms Found.Pnp150.in_SPR
#print axioms Found.Pnp150.hc_compat
#print axioms Found.Pnp150.t0_sub
#print axioms Found.Pnp150.ansV_free
#print axioms Found.Pnp150.ans_avail
#print axioms Found.Pnp150.qlen
#print axioms Found.Pnp150.q_pos
#print axioms Found.Pnp150.r_notin_q
#print axioms Found.Pnp150.out_a
#print axioms Found.Pnp150.hc_next
#print axioms Found.Pnp150.sp_app
#print axioms Found.Pnp150.dec_cons_eq
#print axioms Found.Pnp150.res_unfold
#print axioms Found.Pnp150.do_unfold
#print axioms Found.Pnp150.dec_step
#print axioms Found.Pnp150.core
#print axioms Found.Pnp150.goal_le
#print axioms Found.Pnp150.goal_all
#print axioms Found.Pnp150.exists_code
