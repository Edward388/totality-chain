/-
  T330 piece 135. found/Pnp135 -- the pigeonhole sequents are true under a k-evaluation of the
  restricted literals (proof complexity ladder, step 3: bounded-depth Frege).

  With a variable code cd i j for "pigeon i sits in hole j", the pigeon sequent of i is the list
  of literals cd i j (j in Hl), and the hole sequent of i, i', j (i different from i') is the
  pair of negated literals cd i j, cd i' j; phpH lists all of them. A restriction r0 (a matching
  over Pg x Hl) leaves the free pigeons Pg' and free holes Hl'. The literal conditions (LitOk)
  are those of the decision trees "ask pigeon i": a literal fixed true by r0 has the empty true
  branch, a literal fixed false has the empty false branch, and for free i, j the literal cd i j
  has the true branch [(i, j)] and the false branches [(i, j')] for the other free holes j'.
  Proved:
    * pig_tr: a pigeon sequent is true when k < |Hl'|;
    * hole_tr: a hole sequent is true when k + 2 <= |Hl'|;
    * mem_phpH, hyp_tr: every sequent of phpH is true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp134

namespace Found.Pnp135

open Found.Pnp115 (anyL mem_cons_cases beq_eq)
open Found.Pnp116 (anyL_ex mem_app)
open Found.Pnp119 (cm mem_cm)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp122 (anyL_false_all)
open Found.Pnp123 (Dist)
open Found.Pnp124 (len_mapL)
open Found.Pnp127 (mem_mapL_inv)
open Found.Pnp132 (Fm dual)
open Found.Pnp133 (Cons Compat Mt free_pair free_hole ne_of_beq_false)
open Found.Pnp134 (KC LineOk Tr)

def pigS (cd : Nat -> Nat -> Nat) (Hl : List Nat) (i : Nat) : List Fm := mapL (fun j => Fm.lit (cd i j) true) Hl
def holeS (cd : Nat -> Nat -> Nat) (i i' j : Nat) : List Fm := [Fm.lit (cd i j) false, Fm.lit (cd i' j) false]
def selH (b : Bool) (x : List (List Fm)) : List (List Fm) := match b with | true => [] | false => x
def holes1 (cd : Nat -> Nat -> Nat) (Pg : List Nat) (j : Nat) : List (List Fm) :=
  cm (fun i => cm (fun i' => selH (Nat.beq i i') [holeS cd i i' j]) Pg) Pg
def phpH (cd : Nat -> Nat -> Nat) (Pg Hl : List Nat) : List (List Fm) := mapL (pigS cd Hl) Pg ++ cm (holes1 cd Pg) Hl

theorem mem_phpH (cd : Nat -> Nat -> Nat) (Pg Hl : List Nat) (G : List Fm) (h : G ∈ phpH cd Pg Hl) :
    (Exists fun i => i ∈ Pg /\ G = pigS cd Hl i) \/
    (Exists fun j => j ∈ Hl /\ Exists fun i => i ∈ Pg /\ Exists fun i' => i' ∈ Pg /\ Not (i = i') /\ G = holeS cd i i' j) := by
  cases mem_app G _ _ h with
  | inl a => exact Or.inl (mem_mapL_inv _ G Pg a)
  | inr b =>
    cases mem_cm _ G Hl b with
    | intro j hj =>
      cases mem_cm _ G Pg hj.2 with
      | intro i hi =>
        cases mem_cm _ G Pg hi.2 with
        | intro i' hi' =>
          have hm : G ∈ selH (Nat.beq i i') [holeS cd i i' j] := hi'.2
          cases e : Nat.beq i i' with
          | true => rw [e] at hm; exact nomatch hm
          | false =>
            rw [e] at hm
            have hm' : G ∈ [holeS cd i i' j] := hm
            cases mem_cons_cases hm' with
            | inr h2 => exact nomatch h2
            | inl q => exact Or.inr (Exists.intro j (And.intro hj.1 (Exists.intro i (And.intro hi.1
                (Exists.intro i' (And.intro hi'.1 (And.intro (ne_of_beq_false i i' e) q)))))))

/-- The free pigeons and holes of a restriction. -/
structure Free (Pg Hl Pg' Hl' : List Nat) (r0 : List (Nat × Nat)) : Prop where
  f1 : forall i, i ∈ Pg -> (forall p, p ∈ r0 -> Not (p.1 = i)) -> i ∈ Pg'
  f2 : forall j, j ∈ Hl -> (forall p, p ∈ r0 -> Not (p.2 = j)) -> j ∈ Hl'
  f3 : forall j, j ∈ Hl' -> j ∈ Hl
  mt0 : Mt Pg Hl r0
  dist : Dist Hl'

/-- The literal conditions under the restriction r0. -/
structure LitOk (Pg Hl Pg' Hl' : List Nat) (r0 : List (Nat × Nat)) (cd : Nat -> Nat -> Nat)
    (T : Fm -> List (Nat × Nat) -> Prop) : Prop where
  l1 : forall p, p ∈ r0 -> T (Fm.lit (cd p.1 p.2) true) []
  l2 : forall p, p ∈ r0 -> forall j, j ∈ Hl -> Not (j = p.2) -> T (Fm.lit (cd p.1 j) false) []
  l3 : forall p, p ∈ r0 -> forall i, i ∈ Pg -> Not (i = p.1) -> T (Fm.lit (cd i p.2) false) []
  l4 : forall i, i ∈ Pg' -> forall j, j ∈ Hl' -> T (Fm.lit (cd i j) true) [(i, j)]
  l5 : forall i, i ∈ Pg' -> forall j, j ∈ Hl' -> forall j', j' ∈ Hl' -> Not (j' = j) -> T (Fm.lit (cd i j) false) [(i, j')]

theorem compat_nil (r : List (Nat × Nat)) : Compat r [] := fun _ _ _ hq => nomatch hq

theorem compat_pair (Pg Hl : List Nat) (r : List (Nat × Nat)) (hr : Mt Pg Hl r) (p : Nat × Nat) (hp : p ∈ r)
    (i : Nat) (pe : p.1 = i) : Compat r [(i, p.2)] := fun q hq x hx => by
  cases mem_cons_cases hx with
  | inr h2 => exact nomatch h2
  | inl ex =>
    rw [ex]
    have c := hr.cons q hq p hp
    exact And.intro (fun a => c.1 (a.trans pe.symm)) (fun b => (c.2 b).trans pe)

theorem none_of_anyL {α : Type} (g : α -> Nat) (i : Nat) (L : List α) (e : anyL (fun p => Nat.beq (g p) i) L = false) :
    forall p, p ∈ L -> Not (g p = i) := fun p hp =>
  ne_of_beq_false _ _ (anyL_false_all (fun p => Nat.beq (g p) i) L e p hp)

section
variable {Pg Hl Pg' Hl' : List Nat} {r0 : List (Nat × Nat)} {k : Nat} {T : Fm -> List (Nat × Nat) -> Prop}

theorem pig_tr (cd : Nat -> Nat -> Nat) (hF : Free Pg Hl Pg' Hl' r0) (hT : LitOk Pg Hl Pg' Hl' r0 cd T)
    (hk : k + 1 <= Hl'.length) (i : Nat) (hi : i ∈ Pg)
    (hL : LineOk Pg' Hl' k T (pigS cd Hl i)) : Tr T (pigS cd Hl i) := by
  intro r hr
  have rr := hL.1 r hr
  have e4 := hL.2.2.2 r hr
  have key : forall j, j ∈ Hl -> forall t, T (Fm.lit (cd i j) true) t -> Compat r t -> False := fun j hj t ht hc =>
    e4 _ (mem_mapL (fun j => Fm.lit (cd i j) true) j Hl hj) t ht hc
  cases e : anyL (fun p : Nat × Nat => Nat.beq p.1 i) r0 with
  | true =>
    cases anyL_ex _ r0 e with
    | intro p hp =>
      have pe : p.1 = i := beq_eq _ _ hp.2
      have t := hT.l1 p hp.1
      rw [pe] at t
      exact key p.2 (hF.mt0.rng p hp.1).2 [] t (compat_nil r)
  | false =>
    have iP := hF.f1 i hi (none_of_anyL Prod.fst i r0 e)
    cases e2 : anyL (fun p : Nat × Nat => Nat.beq p.1 i) r with
    | true =>
      cases anyL_ex _ r e2 with
      | intro p hp =>
        have pe : p.1 = i := beq_eq _ _ hp.2
        have h2 := (rr.1.rng p hp.1).2
        exact key p.2 (hF.f3 _ h2) _ (hT.l4 i iP p.2 h2) (compat_pair Pg' Hl' r rr.1 p hp.1 i pe)
    | false =>
      cases free_pair Hl' hF.dist r (Nat.lt_of_le_of_lt rr.2.1 hk) i (none_of_anyL Prod.fst i r e2) with
      | intro j hj => exact key j (hF.f3 j hj.1) _ (hT.l4 i iP j hj.1) hj.2

theorem hole_tr (cd : Nat -> Nat -> Nat) (hF : Free Pg Hl Pg' Hl' r0) (hT : LitOk Pg Hl Pg' Hl' r0 cd T)
    (hk : k + 2 <= Hl'.length) (i i' j : Nat) (hi : i ∈ Pg) (hi2 : i' ∈ Pg) (hj : j ∈ Hl) (hii : Not (i = i'))
    (hL : LineOk Pg' Hl' k T (holeS cd i i' j)) : Tr T (holeS cd i i' j) := by
  intro r hr
  have rr := hL.1 r hr
  have e4 := hL.2.2.2 r hr
  have k1 : forall t, T (Fm.lit (cd i j) false) t -> Compat r t -> False := fun t ht hc => e4 _ (List.Mem.head _) t ht hc
  have k2 : forall t, T (Fm.lit (cd i' j) false) t -> Compat r t -> False := fun t ht hc =>
    e4 _ (List.Mem.tail _ (List.Mem.head _)) t ht hc
  have lt1 : r.length < Hl'.length := Nat.lt_of_le_of_lt rr.2.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_trans (Nat.le_succ _) hk))
  cases e : anyL (fun p : Nat × Nat => Nat.beq p.2 j) r0 with
  | true =>
    cases anyL_ex _ r0 e with
    | intro p hp =>
      have pj : p.2 = j := beq_eq _ _ hp.2
      cases ei : Nat.beq p.1 i with
      | true =>
        have pi : p.1 = i := beq_eq _ _ ei
        have t := hT.l3 p hp.1 i' hi2 (fun q => hii ((q.trans pi).symm))
        rw [pj] at t
        exact k2 [] t (compat_nil r)
      | false =>
        have t := hT.l3 p hp.1 i hi (fun q => ne_of_beq_false _ _ ei q.symm)
        rw [pj] at t
        exact k1 [] t (compat_nil r)
  | false =>
    have hjf := none_of_anyL Prod.snd j r0 e
    have jH := hF.f2 j hj hjf
    cases e1 : anyL (fun p : Nat × Nat => Nat.beq p.1 i) r0 with
    | true =>
      cases anyL_ex _ r0 e1 with
      | intro p hp =>
        have pi : p.1 = i := beq_eq _ _ hp.2
        have t := hT.l2 p hp.1 j hj (fun q => hjf p hp.1 q.symm)
        rw [pi] at t
        exact k1 [] t (compat_nil r)
    | false =>
      have iP := hF.f1 i hi (none_of_anyL Prod.fst i r0 e1)
      cases e2 : anyL (fun p : Nat × Nat => Nat.beq p.1 i') r0 with
      | true =>
        cases anyL_ex _ r0 e2 with
        | intro p hp =>
          have pi : p.1 = i' := beq_eq _ _ hp.2
          have t := hT.l2 p hp.1 j hj (fun q => hjf p hp.1 q.symm)
          rw [pi] at t
          exact k2 [] t (compat_nil r)
      | false =>
        have iP2 := hF.f1 i' hi2 (none_of_anyL Prod.fst i' r0 e2)
        cases e3 : anyL (fun p : Nat × Nat => Nat.beq p.1 i) r with
        | true =>
          cases anyL_ex _ r e3 with
          | intro p hp =>
            have pi : p.1 = i := beq_eq _ _ hp.2
            have p2H := (rr.1.rng p hp.1).2
            cases ej : Nat.beq p.2 j with
            | false =>
              exact k1 _ (hT.l5 i iP j jH p.2 p2H (ne_of_beq_false _ _ ej)) (compat_pair Pg' Hl' r rr.1 p hp.1 i pi)
            | true =>
              have pj : p.2 = j := beq_eq _ _ ej
              cases e4' : anyL (fun q : Nat × Nat => Nat.beq q.1 i') r with
              | true =>
                cases anyL_ex _ r e4' with
                | intro q hq =>
                  have qi : q.1 = i' := beq_eq _ _ hq.2
                  have qne : Not (q.2 = j) := fun qj =>
                    hii ((pi.symm.trans ((rr.1.cons q hq.1 p hp.1).2 (qj.trans pj.symm)).symm).trans qi)
                  exact k2 _ (hT.l5 i' iP2 j jH q.2 (rr.1.rng q hq.1).2 qne) (compat_pair Pg' Hl' r rr.1 q hq.1 i' qi)
              | false =>
                cases free_pair Hl' hF.dist r lt1 i' (none_of_anyL Prod.fst i' r e4') with
                | intro j' hj' =>
                  have jne : Not (j' = j) := fun q =>
                    hii (pi.symm.trans ((hj'.2 p hp.1 (i', j') (List.Mem.head _)).2 (pj.trans q.symm)))
                  exact k2 _ (hT.l5 i' iP2 j jH j' hj'.1 jne) hj'.2
        | false =>
          have hfi := none_of_anyL Prod.fst i r e3
          have ll : (j :: mapL Prod.snd r).length < Hl'.length := by
            show (mapL Prod.snd r).length + 1 < Hl'.length
            rw [len_mapL]
            exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.lt_of_le_of_lt rr.2.1 (Nat.lt_succ_self k))) hk
          cases free_hole Hl' (j :: mapL Prod.snd r) hF.dist ll with
          | intro j' hj' =>
            have jne : Not (j' = j) := fun q => hj'.2 (q ▸ List.Mem.head _)
            refine k1 _ (hT.l5 i iP j jH j' hj'.1 jne) (fun q hq x hx => ?_)
            cases mem_cons_cases hx with
            | inr h2 => exact nomatch h2
            | inl ex =>
              rw [ex]
              refine And.intro (fun a => absurd a (hfi q hq)) (fun b => ?_)
              have t := mem_mapL Prod.snd q r hq
              rw [b] at t
              exact absurd (List.Mem.tail j t) hj'.2

/-- Every pigeonhole sequent is true under a k-evaluation of the restricted literals. -/
theorem hyp_tr (cd : Nat -> Nat -> Nat) (hF : Free Pg Hl Pg' Hl' r0) (hT : LitOk Pg Hl Pg' Hl' r0 cd T)
    (hk : k + 2 <= Hl'.length) (hL : forall G, G ∈ phpH cd Pg Hl -> LineOk Pg' Hl' k T G) :
    forall G, G ∈ phpH cd Pg Hl -> Tr T G := by
  intro G hG
  cases mem_phpH cd Pg Hl G hG with
  | inl a =>
    cases a with
    | intro i hi =>
      rw [hi.2]
      rw [hi.2] at hG
      exact pig_tr cd hF hT (Nat.le_trans (Nat.le_succ _) hk) i hi.1 (hL _ hG)
  | inr b =>
    cases b with
    | intro j hj =>
      cases hj.2 with
      | intro i hi =>
        cases hi.2 with
        | intro i' hi' =>
          rw [hi'.2.2]
          rw [hi'.2.2] at hG
          exact hole_tr cd hF hT hk i i' j hi.1 hi'.1 hj.1 hi'.2.1 (hL _ hG)

end

end Found.Pnp135

#print axioms Found.Pnp135.mem_phpH
#print axioms Found.Pnp135.compat_nil
#print axioms Found.Pnp135.compat_pair
#print axioms Found.Pnp135.none_of_anyL
#print axioms Found.Pnp135.pig_tr
#print axioms Found.Pnp135.hole_tr
#print axioms Found.Pnp135.hyp_tr
