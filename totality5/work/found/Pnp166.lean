/-
  T330 piece 166. found/Pnp166 -- the pigeonhole sequents are true under the literal conditions
  of restricted "ask pigeon i" trees (proof complexity ladder, step 3: bounded-depth Frege).

  Pnp135's literal condition l3 (a literal whose hole is taken by another pigeon has the empty
  false branch) fails for restricted query trees: there the false branches of x(i, p.2), i free,
  are [(i, j')] for the free holes j'. LitOk2 replaces l3 by
    l3': for p in r0, i in Pg' and j' in Hl', T (lit (cd i p.2) false) [(i, j')],
  keeping l1, l2, l4, l5. Proved again under LitOk2: pig_tr2, hole_side (the new case: a free
  pigeon whose hole is taken has a false branch compatible with any short matching), hole_tr2,
  hyp_tr2 (every sequent of phpH is true when k + 2 <= |Hl'|).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp165

namespace Found.Pnp166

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
open Found.Pnp135 (pigS holeS phpH mem_phpH Free compat_nil compat_pair none_of_anyL)

/-- The literal conditions of restricted query trees. -/
structure LitOk2 (Pg Hl Pg' Hl' : List Nat) (r0 : List (Nat × Nat)) (cd : Nat -> Nat -> Nat)
    (T : Fm -> List (Nat × Nat) -> Prop) : Prop where
  l1 : forall p, p ∈ r0 -> T (Fm.lit (cd p.1 p.2) true) []
  l2 : forall p, p ∈ r0 -> forall j, j ∈ Hl -> Not (j = p.2) -> T (Fm.lit (cd p.1 j) false) []
  l3 : forall p, p ∈ r0 -> forall i, i ∈ Pg' -> forall j', j' ∈ Hl' -> T (Fm.lit (cd i p.2) false) [(i, j')]
  l4 : forall i, i ∈ Pg' -> forall j, j ∈ Hl' -> T (Fm.lit (cd i j) true) [(i, j)]
  l5 : forall i, i ∈ Pg' -> forall j, j ∈ Hl' -> forall j', j' ∈ Hl' -> Not (j' = j) -> T (Fm.lit (cd i j) false) [(i, j')]

section
variable {Pg Hl Pg' Hl' : List Nat} {r0 : List (Nat × Nat)} {k : Nat} {T : Fm -> List (Nat × Nat) -> Prop}

theorem pig_tr2 (cd : Nat -> Nat -> Nat) (hF : Free Pg Hl Pg' Hl' r0) (hT : LitOk2 Pg Hl Pg' Hl' r0 cd T)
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

/-- A hole sequent literal whose hole is taken by another pigeon. -/
theorem hole_side (cd : Nat -> Nat -> Nat) (hF : Free Pg Hl Pg' Hl' r0) (hT : LitOk2 Pg Hl Pg' Hl' r0 cd T)
    (r : List (Nat × Nat)) (hr : Mt Pg' Hl' r) (lt1 : r.length < Hl'.length) (p : Nat × Nat) (hp : p ∈ r0)
    (x : Nat) (hx : x ∈ Pg) (hne : Not (x = p.1))
    (K : forall t, T (Fm.lit (cd x p.2) false) t -> Compat r t -> False) : False := by
  cases e1 : anyL (fun q : Nat × Nat => Nat.beq q.1 x) r0 with
  | true =>
    cases anyL_ex _ r0 e1 with
    | intro q hq =>
      have qx : q.1 = x := beq_eq _ _ hq.2
      have qne : Not (p.2 = q.2) := fun e => hne (qx.symm.trans ((hF.mt0.cons q hq.1 p hp).2 e.symm))
      have t := hT.l2 q hq.1 p.2 (hF.mt0.rng p hp).2 qne
      rw [qx] at t
      exact K [] t (compat_nil r)
  | false =>
    have xP := hF.f1 x hx (none_of_anyL Prod.fst x r0 e1)
    cases e2 : anyL (fun q : Nat × Nat => Nat.beq q.1 x) r with
    | true =>
      cases anyL_ex _ r e2 with
      | intro q hq =>
        have qx : q.1 = x := beq_eq _ _ hq.2
        exact K _ (hT.l3 p hp x xP q.2 (hr.rng q hq.1).2) (compat_pair Pg' Hl' r hr q hq.1 x qx)
    | false =>
      cases free_pair Hl' hF.dist r lt1 x (none_of_anyL Prod.fst x r e2) with
      | intro j' hj' => exact K _ (hT.l3 p hp x xP j' hj'.1) hj'.2

theorem hole_tr2 (cd : Nat -> Nat -> Nat) (hF : Free Pg Hl Pg' Hl' r0) (hT : LitOk2 Pg Hl Pg' Hl' r0 cd T)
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
        exact hole_side cd hF hT r rr.1 lt1 p hp.1 i' hi2 (fun q => hii (pi.symm.trans q.symm))
          (fun t ht hc => k2 t (pj ▸ ht) hc)
      | false =>
        exact hole_side cd hF hT r rr.1 lt1 p hp.1 i hi (fun q => ne_of_beq_false _ _ ei q.symm)
          (fun t ht hc => k1 t (pj ▸ ht) hc)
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
theorem hyp_tr2 (cd : Nat -> Nat -> Nat) (hF : Free Pg Hl Pg' Hl' r0) (hT : LitOk2 Pg Hl Pg' Hl' r0 cd T)
    (hk : k + 2 <= Hl'.length) (hL : forall G, G ∈ phpH cd Pg Hl -> LineOk Pg' Hl' k T G) :
    forall G, G ∈ phpH cd Pg Hl -> Tr T G := by
  intro G hG
  cases mem_phpH cd Pg Hl G hG with
  | inl a =>
    cases a with
    | intro i hi =>
      rw [hi.2]
      rw [hi.2] at hG
      exact pig_tr2 cd hF hT (Nat.le_trans (Nat.le_succ _) hk) i hi.1 (hL _ hG)
  | inr b =>
    cases b with
    | intro j hj =>
      cases hj.2 with
      | intro i hi =>
        cases hi.2 with
        | intro i' hi' =>
          rw [hi'.2.2]
          rw [hi'.2.2] at hG
          exact hole_tr2 cd hF hT hk i i' j hi.1 hi'.1 hj.1 hi'.2.1 (hL _ hG)

end

end Found.Pnp166

#print axioms Found.Pnp166.pig_tr2
#print axioms Found.Pnp166.hole_side
#print axioms Found.Pnp166.hole_tr2
#print axioms Found.Pnp166.hyp_tr2
