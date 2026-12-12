/-
  T330 piece 147. found/Pnp147 -- the replay rp of the decoder follows the query part qv of the
  canonical tree (proof complexity ladder, step 3: bounded-depth Frege).

  A branch of qv tau vs (nw ++ p) is split into the answers q given while querying the vertices
  vs (each entry is the queried vertex and the answering vertex; mkP turns it into a pair) and
  the rest: either the term is contained in the path (true leaf) or the rest is a branch of the
  continuation; every vertex of vs is matched in the final path. If the answer indices ans pick the answering vertices from the candidate list C
  (Idx), the replay rp reproduces the answered pairs: with budget b' + |q| it returns
  (pushQ q nw, ans0, b') (rp_full), and with budget |q1| for a prefix q1 of q it stops there and
  returns (pushQ q1 nw, ans0, 0) (rp_part). Proved:
    * anyL_tail, matchedB_tail: a vertex free below a longer path is free below the shorter;
    * beq_self, mem_pushQ_nw, matchedB_mono, sub_pushQ: paths only grow;
    * rp_skip, rp_new: one step of the replay;
    * qv_rp: the branch decomposition with rp_full and rp_part;
    * diffP_congr: diffP only looks at membership of the pairs of its first list.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp146

namespace Found.Pnp147

open Found.Pnp115 (anyL mem_cons_cases)
open Found.Pnp136 (MT MTL brs mem_brsP mem_brsH)
open Found.Pnp139 (bsel usedP usedH)
open Found.Pnp141 (vtx memP subB qv frH frP mem_filt mkCh mkCh_inch not_not_used)
open Found.Pnp146 (diffP getD mkPair matchedB rp)

/-- The pair of an answered query (queried vertex, answering vertex). -/
def mkP (e : (Bool × Nat) × Nat) : Nat × Nat := bsel e.1.1 (e.1.2, e.2) (e.2, e.1.2)

/-- The pairs of the answers, root first. -/
def pq : List ((Bool × Nat) × Nat) -> List (Nat × Nat)
  | [] => []
  | e :: q => mkP e :: pq q

/-- The pairs of the answers pushed on nw, latest first. -/
def pushQ : List ((Bool × Nat) × Nat) -> List (Nat × Nat) -> List (Nat × Nat)
  | [], nw => nw
  | e :: q, nw => pushQ q (mkP e :: nw)

/-- The answer indices pick the answering vertices from C. -/
def Idx (C : List (Bool × Nat)) : List ((Bool × Nat) × Nat) -> List Nat -> Prop
  | [], [] => True
  | e :: q, a :: ans => (getD (true, 0) C a).2 = e.2 /\ Idx C q ans
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem anyL_tail {α : Type} (g : α -> Bool) (a : α) (l : List α) (h : anyL g (a :: l) = false) : anyL g l = false := by
  have h' : (g a || anyL g l) = false := h
  cases e : g a with
  | true => rw [e] at h'; exact Bool.noConfusion h'
  | false => rw [e] at h'; exact h'

theorem matchedB_tail (v : Bool × Nat) (c : Nat × Nat) (P : List (Nat × Nat)) (h : matchedB v (c :: P) = false) :
    matchedB v P = false := by
  cases v with
  | mk b n =>
    cases b with
    | true => exact anyL_tail (fun x : Nat × Nat => Nat.beq x.1 n) c P h
    | false => exact anyL_tail (fun x : Nat × Nat => Nat.beq x.2 n) c P h

theorem rp_skip (C : List (Bool × Nat)) (v : Bool × Nat) (vs : List (Bool × Nat)) (p nw : List (Nat × Nat))
    (h : matchedB v (nw ++ p) = true) : forall (ans : List Nat) (b : Nat), rp C (v :: vs) p nw ans b = rp C vs p nw ans b
  | [], 0 => by cases vs <;> rfl
  | [], _ + 1 => by cases vs <;> rfl
  | _ :: _, 0 => by cases vs <;> rfl
  | a :: ans, b + 1 => by
    show bsel (matchedB v (nw ++ p)) (rp C vs p nw (a :: ans) (b + 1))
      (rp C vs p (mkPair v (getD (true, 0) C a) :: nw) ans b) = rp C vs p nw (a :: ans) (b + 1)
    rw [h]
    rfl

theorem rp_new (C : List (Bool × Nat)) (v : Bool × Nat) (vs : List (Bool × Nat)) (p nw : List (Nat × Nat))
    (h : matchedB v (nw ++ p) = false) (a : Nat) (ans : List Nat) (b : Nat) :
    rp C (v :: vs) p nw (a :: ans) (b + 1) = rp C vs p (mkPair v (getD (true, 0) C a) :: nw) ans b := by
  show bsel (matchedB v (nw ++ p)) (rp C vs p nw (a :: ans) (b + 1))
    (rp C vs p (mkPair v (getD (true, 0) C a) :: nw) ans b) = rp C vs p (mkPair v (getD (true, 0) C a) :: nw) ans b
  rw [h]
  rfl

theorem rp_zero (C : List (Bool × Nat)) (vs : List (Bool × Nat)) (p nw : List (Nat × Nat)) :
    forall ans : List Nat, rp C vs p nw ans 0 = (nw, ans, 0)
  | [] => by cases vs <;> rfl
  | _ :: _ => by cases vs <;> rfl

theorem idx_nil (C : List (Bool × Nat)) : forall ans : List Nat, Idx C [] ans -> ans = []
  | [], _ => rfl
  | _ :: _, h => False.elim h

theorem app_nil_eq {α : Type} : forall (q1 q2 : List α), ([] : List α) = q1 ++ q2 -> q1 = []
  | [], _, _ => rfl
  | _ :: _, _, h => by cases h

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem mem_pushQ_nw (c : Nat × Nat) : forall (q : List ((Bool × Nat) × Nat)) (nw : List (Nat × Nat)), c ∈ nw -> c ∈ pushQ q nw
  | [], _, h => h
  | e :: q, nw, h => mem_pushQ_nw c q (mkP e :: nw) (List.Mem.tail _ h)

theorem matchedB_mono (v : Bool × Nat) (L L' : List (Nat × Nat)) (h : matchedB v L = true) (hs : forall c, c ∈ L -> c ∈ L') :
    matchedB v L' = true := by
  cases v with
  | mk b n =>
    cases b with
    | true =>
      cases Found.Pnp116.anyL_ex (fun x : Nat × Nat => Nat.beq x.1 n) L h with
      | intro c hc => exact Found.Pnp115.anyL_true (fun x : Nat × Nat => Nat.beq x.1 n) c hc.2 L' (hs c hc.1)
    | false =>
      cases Found.Pnp116.anyL_ex (fun x : Nat × Nat => Nat.beq x.2 n) L h with
      | intro c hc => exact Found.Pnp115.anyL_true (fun x : Nat × Nat => Nat.beq x.2 n) c hc.2 L' (hs c hc.1)

theorem sub_pushQ (q : List ((Bool × Nat) × Nat)) (nw p : List (Nat × Nat)) (c : Nat × Nat) (h : c ∈ nw ++ p) :
    c ∈ pushQ q nw ++ p := by
  cases Found.Pnp116.mem_app c nw p h with
  | inl h1 => exact Found.Pnp116.mem_app_l c p _ (mem_pushQ_nw c q nw h1)
  | inr h2 => exact Found.Pnp116.mem_app_r c p _ h2

/-- Answer entries: queried vertex in vs, free at the start, answer free at the start. -/
def AnsOk (Pg Hl : List Nat) (vs : List (Bool × Nat)) (P : List (Nat × Nat)) (e : (Bool × Nat) × Nat) : Prop :=
  e.1 ∈ vs /\ matchedB e.1 P = false /\
  (e.1.1 = true -> e.2 ∈ Hl /\ usedH P e.2 = false) /\ (e.1.1 = false -> e.2 ∈ Pg /\ usedP P e.2 = false)

theorem ansOk_tail (Pg Hl : List Nat) (v : Bool × Nat) (vs : List (Bool × Nat)) (c : Nat × Nat) (P : List (Nat × Nat))
    (e : (Bool × Nat) × Nat) (h : AnsOk Pg Hl vs (c :: P) e) : AnsOk Pg Hl (v :: vs) P e :=
  And.intro (List.Mem.tail v h.1) (And.intro (matchedB_tail e.1 c P h.2.1)
    (And.intro (fun t => And.intro (h.2.2.1 t).1 (anyL_tail (fun x : Nat × Nat => Nat.beq x.2 e.2) c P (h.2.2.1 t).2))
      (fun f => And.intro (h.2.2.2 f).1 (anyL_tail (fun x : Nat × Nat => Nat.beq x.1 e.2) c P (h.2.2.2 f).2))))

/-- The branch decomposition of the query part and its replay. -/
theorem qv_rp (Pg Hl : List Nat) (k : List (Nat × Nat) -> MT) (tau : List (Nat × Nat)) :
    forall (vs : List (Bool × Nat)) (p nw : List (Nat × Nat)) (x : List (Nat × Nat) × Bool),
    x ∈ brs (qv Pg Hl k tau vs (nw ++ p)) ->
    Exists fun q : List ((Bool × Nat) × Nat) => Exists fun rest : List (Nat × Nat) =>
      x.1 = pq q ++ rest /\
      ((subB tau (pushQ q nw ++ p) = true /\ rest = [] /\ x.2 = true) \/
       (subB tau (pushQ q nw ++ p) = false /\ (rest, x.2) ∈ brs (k (pushQ q nw ++ p)))) /\
      (forall e, e ∈ q -> AnsOk Pg Hl vs (nw ++ p) e) /\
      (forall v, v ∈ vs -> matchedB v (pushQ q nw ++ p) = true) /\
      (forall (C : List (Bool × Nat)) (ans ans0 : List Nat) (b' : Nat), Idx C q ans ->
        rp C vs p nw (ans ++ ans0) (b' + q.length) = (pushQ q nw, ans0, b')) /\
      (forall (C : List (Bool × Nat)) (q1 q2 : List ((Bool × Nat) × Nat)) (ans1 ans0 : List Nat), q = q1 ++ q2 -> Idx C q1 ans1 ->
        rp C vs p nw (ans1 ++ ans0) q1.length = (pushQ q1 nw, ans0, 0))
  | [], p, nw, (x1, x2), hx => by
    have hx' : (x1, x2) ∈ brs (bsel (subB tau (nw ++ p)) (.leaf true) (k (nw ++ p))) := hx
    refine Exists.intro [] (Exists.intro x1 (And.intro rfl (And.intro ?_ (And.intro (fun e he => nomatch he)
      (And.intro (fun v hv => nomatch hv) (And.intro ?_ ?_))))))
    · cases e : subB tau (nw ++ p) with
      | true =>
        rw [e] at hx'
        cases mem_cons_cases hx' with
        | inr h2 => exact nomatch h2
        | inl ex =>
          injection ex with e1 e2
          exact Or.inl (And.intro e (And.intro e1 e2))
      | false =>
        rw [e] at hx'
        exact Or.inr (And.intro e hx')
    · intro C ans ans0 b' hI
      rw [idx_nil C ans hI]
      rfl
    · intro C q1 q2 ans1 ans0 hq hI
      rw [app_nil_eq q1 q2 hq] at hI
      rw [app_nil_eq q1 q2 hq, idx_nil C ans1 hI]
      rfl
  | (true, i) :: vs, p, nw, x, hx => by
    have hx' : x ∈ brs (bsel (usedP (nw ++ p) i) (qv Pg Hl k tau vs (nw ++ p))
      (.qp i (mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: (nw ++ p))) (frH Hl (nw ++ p))))) := hx
    cases eu : usedP (nw ++ p) i with
    | true =>
      rw [eu] at hx'
      cases qv_rp Pg Hl k tau vs p nw x hx' with
      | intro q hq =>
        cases hq with
        | intro rest h =>
          refine Exists.intro q (Exists.intro rest (And.intro h.1 (And.intro h.2.1 (And.intro
            (fun e he => ?_) (And.intro (fun v hv => ?_) (And.intro (fun C ans ans0 b' hI => ?_) (fun C q1 q2 ans1 ans0 hq hI => ?_)))))))
          · have r := h.2.2.1 e he
            exact And.intro (List.Mem.tail _ r.1) r.2
          · cases mem_cons_cases hv with
            | inl q0 => rw [q0]; exact matchedB_mono (true, i) (nw ++ p) _ eu (sub_pushQ q nw p)
            | inr h2 => exact h.2.2.2.1 v h2
          · rw [rp_skip C (true, i) vs p nw eu]
            exact h.2.2.2.2.1 C ans ans0 b' hI
          · rw [rp_skip C (true, i) vs p nw eu]
            exact h.2.2.2.2.2 C q1 q2 ans1 ans0 hq hI
    | false =>
      rw [eu] at hx'
      cases mem_brsP i x (mkCh (fun j => qv Pg Hl k tau vs ((i, j) :: (nw ++ p))) (frH Hl (nw ++ p))) hx' with
      | intro j hj =>
        cases hj with
        | intro t ht =>
          have mc := mkCh_inch _ j t _ ht.1
          cases ht.2 with
          | intro y hy =>
            have hy1 : y ∈ brs (qv Pg Hl k tau vs (((i, j) :: nw) ++ p)) := by
              have q0 := hy.1
              rw [mc.2] at q0
              exact q0
            have mf := mem_filt _ j Hl mc.1
            cases qv_rp Pg Hl k tau vs p ((i, j) :: nw) y hy1 with
            | intro q hq =>
              cases hq with
              | intro rest h =>
                refine Exists.intro (((true, i), j) :: q) (Exists.intro rest (And.intro ?_ (And.intro ?_ (And.intro
                  (fun e he => ?_) (And.intro (fun v hv => ?_) (And.intro (fun C ans ans0 b' hI => ?_) (fun C q1 q2 ans1 ans0 hq hI => ?_)))))))
                · rw [hy.2]
                  show (i, j) :: y.1 = (i, j) :: (pq q ++ rest)
                  rw [h.1]
                · rw [hy.2]
                  exact h.2.1
                · cases mem_cons_cases he with
                  | inl q0 =>
                    rw [q0]
                    exact And.intro (List.Mem.head _) (And.intro eu (And.intro
                      (fun _ => And.intro mf.1 (not_not_used _ mf.2)) (fun f => Bool.noConfusion f)))
                  | inr h2 => exact ansOk_tail Pg Hl (true, i) vs (i, j) (nw ++ p) e (h.2.2.1 e h2)
                · cases mem_cons_cases hv with
                  | inl q0 =>
                    rw [q0]
                    exact Found.Pnp115.anyL_true (fun x : Nat × Nat => Nat.beq x.1 i) (i, j) (beq_self i) _
                      (Found.Pnp116.mem_app_l (i, j) p _ (mem_pushQ_nw (i, j) q ((i, j) :: nw) (List.Mem.head nw)))
                  | inr h2 => exact h.2.2.2.1 v h2
                · cases ans with
                  | nil => exact False.elim hI
                  | cons a ans' =>
                    have hI' : (getD (true, 0) C a).2 = j /\ Idx C q ans' := hI
                    show rp C ((true, i) :: vs) p nw (a :: (ans' ++ ans0)) ((b' + q.length) + 1) = _
                    rw [rp_new C (true, i) vs p nw eu a (ans' ++ ans0) (b' + q.length)]
                    have em : mkPair (true, i) (getD (true, 0) C a) = (i, j) := by
                      show (i, (getD (true, 0) C a).2) = (i, j)
                      rw [hI'.1]
                    rw [em]
                    exact h.2.2.2.2.1 C ans' ans0 b' hI'.2
                · cases q1 with
                  | nil =>
                    rw [idx_nil C ans1 hI]
                    exact rp_zero C _ p nw ans0
                  | cons e1 q1' =>
                    injection hq with he1 hq'
                    cases ans1 with
                    | nil => exact False.elim hI
                    | cons a ans1' =>
                      have hI' : (getD (true, 0) C a).2 = e1.2 /\ Idx C q1' ans1' := hI
                      show rp C ((true, i) :: vs) p nw (a :: (ans1' ++ ans0)) (q1'.length + 1) = (pushQ q1' (mkP e1 :: nw), ans0, 0)
                      rw [rp_new C (true, i) vs p nw eu a (ans1' ++ ans0) q1'.length, <- he1]
                      have em : mkPair (true, i) (getD (true, 0) C a) = mkP ((true, i), j) := by
                        show (i, (getD (true, 0) C a).2) = (i, j)
                        rw [hI'.1, <- he1]
                      rw [em]
                      exact h.2.2.2.2.2 C q1' q2 ans1' ans0 hq' (by rw [<- he1] at hI'; exact hI'.2)
  | (false, j) :: vs, p, nw, x, hx => by
    have hx' : x ∈ brs (bsel (usedH (nw ++ p) j) (qv Pg Hl k tau vs (nw ++ p))
      (.qh j (mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: (nw ++ p))) (frP Pg (nw ++ p))))) := hx
    cases eu : usedH (nw ++ p) j with
    | true =>
      rw [eu] at hx'
      cases qv_rp Pg Hl k tau vs p nw x hx' with
      | intro q hq =>
        cases hq with
        | intro rest h =>
          refine Exists.intro q (Exists.intro rest (And.intro h.1 (And.intro h.2.1 (And.intro
            (fun e he => ?_) (And.intro (fun v hv => ?_) (And.intro (fun C ans ans0 b' hI => ?_) (fun C q1 q2 ans1 ans0 hq hI => ?_)))))))
          · have r := h.2.2.1 e he
            exact And.intro (List.Mem.tail _ r.1) r.2
          · cases mem_cons_cases hv with
            | inl q0 => rw [q0]; exact matchedB_mono (false, j) (nw ++ p) _ eu (sub_pushQ q nw p)
            | inr h2 => exact h.2.2.2.1 v h2
          · rw [rp_skip C (false, j) vs p nw eu]
            exact h.2.2.2.2.1 C ans ans0 b' hI
          · rw [rp_skip C (false, j) vs p nw eu]
            exact h.2.2.2.2.2 C q1 q2 ans1 ans0 hq hI
    | false =>
      rw [eu] at hx'
      cases mem_brsH j x (mkCh (fun i => qv Pg Hl k tau vs ((i, j) :: (nw ++ p))) (frP Pg (nw ++ p))) hx' with
      | intro i hi =>
        cases hi with
        | intro t ht =>
          have mc := mkCh_inch _ i t _ ht.1
          cases ht.2 with
          | intro y hy =>
            have hy1 : y ∈ brs (qv Pg Hl k tau vs (((i, j) :: nw) ++ p)) := by
              have q0 := hy.1
              rw [mc.2] at q0
              exact q0
            have mf := mem_filt _ i Pg mc.1
            cases qv_rp Pg Hl k tau vs p ((i, j) :: nw) y hy1 with
            | intro q hq =>
              cases hq with
              | intro rest h =>
                refine Exists.intro (((false, j), i) :: q) (Exists.intro rest (And.intro ?_ (And.intro ?_ (And.intro
                  (fun e he => ?_) (And.intro (fun v hv => ?_) (And.intro (fun C ans ans0 b' hI => ?_) (fun C q1 q2 ans1 ans0 hq hI => ?_)))))))
                · rw [hy.2]
                  show (i, j) :: y.1 = (i, j) :: (pq q ++ rest)
                  rw [h.1]
                · rw [hy.2]
                  exact h.2.1
                · cases mem_cons_cases he with
                  | inl q0 =>
                    rw [q0]
                    exact And.intro (List.Mem.head _) (And.intro eu (And.intro
                      (fun f => Bool.noConfusion f) (fun _ => And.intro mf.1 (not_not_used _ mf.2))))
                  | inr h2 => exact ansOk_tail Pg Hl (false, j) vs (i, j) (nw ++ p) e (h.2.2.1 e h2)
                · cases mem_cons_cases hv with
                  | inl q0 =>
                    rw [q0]
                    exact Found.Pnp115.anyL_true (fun x : Nat × Nat => Nat.beq x.2 j) (i, j) (beq_self j) _
                      (Found.Pnp116.mem_app_l (i, j) p _ (mem_pushQ_nw (i, j) q ((i, j) :: nw) (List.Mem.head nw)))
                  | inr h2 => exact h.2.2.2.1 v h2
                · cases ans with
                  | nil => exact False.elim hI
                  | cons a ans' =>
                    have hI' : (getD (true, 0) C a).2 = i /\ Idx C q ans' := hI
                    show rp C ((false, j) :: vs) p nw (a :: (ans' ++ ans0)) ((b' + q.length) + 1) = _
                    rw [rp_new C (false, j) vs p nw eu a (ans' ++ ans0) (b' + q.length)]
                    have em : mkPair (false, j) (getD (true, 0) C a) = (i, j) := by
                      show ((getD (true, 0) C a).2, j) = (i, j)
                      rw [hI'.1]
                    rw [em]
                    exact h.2.2.2.2.1 C ans' ans0 b' hI'.2
                · cases q1 with
                  | nil =>
                    rw [idx_nil C ans1 hI]
                    exact rp_zero C _ p nw ans0
                  | cons e1 q1' =>
                    injection hq with he1 hq'
                    cases ans1 with
                    | nil => exact False.elim hI
                    | cons a ans1' =>
                      have hI' : (getD (true, 0) C a).2 = e1.2 /\ Idx C q1' ans1' := hI
                      show rp C ((false, j) :: vs) p nw (a :: (ans1' ++ ans0)) (q1'.length + 1) = (pushQ q1' (mkP e1 :: nw), ans0, 0)
                      rw [rp_new C (false, j) vs p nw eu a (ans1' ++ ans0) q1'.length, <- he1]
                      have em : mkPair (false, j) (getD (true, 0) C a) = mkP ((false, j), i) := by
                        show ((getD (true, 0) C a).2, j) = (i, j)
                        rw [hI'.1, <- he1]
                      rw [em]
                      exact h.2.2.2.2.2 C q1' q2 ans1' ans0 hq' (by rw [<- he1] at hI'; exact hI'.2)

/-- diffP only looks at the membership of the pairs of its first list. -/
theorem diffP_congr (b1 b2 : List (Nat × Nat)) : forall t : List (Nat × Nat),
    (forall a, a ∈ t -> memP a b1 = memP a b2) -> diffP t b1 = diffP t b2
  | [], _ => rfl
  | x :: t, h => by
    show bsel (memP x b1) (diffP t b1) (x :: diffP t b1) = bsel (memP x b2) (diffP t b2) (x :: diffP t b2)
    rw [h x (List.Mem.head t), diffP_congr b1 b2 t (fun a ha => h a (List.Mem.tail x ha))]

end Found.Pnp147

#print axioms Found.Pnp147.anyL_tail
#print axioms Found.Pnp147.matchedB_tail
#print axioms Found.Pnp147.rp_skip
#print axioms Found.Pnp147.rp_new
#print axioms Found.Pnp147.rp_zero
#print axioms Found.Pnp147.idx_nil
#print axioms Found.Pnp147.app_nil_eq
#print axioms Found.Pnp147.ansOk_tail
#print axioms Found.Pnp147.beq_self
#print axioms Found.Pnp147.mem_pushQ_nw
#print axioms Found.Pnp147.matchedB_mono
#print axioms Found.Pnp147.sub_pushQ
#print axioms Found.Pnp147.qv_rp
#print axioms Found.Pnp147.diffP_congr
