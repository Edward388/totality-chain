/-
  T330 generated piece Sl3436 (gen_seedless.py from found/Pnp3436, seedless count of Pnp3613/Pnp3614). found/Sl3436 -- H67 route (i), near-linear decider, step (c4g-14c-1): the scan step that keeps the
  table bit of the best point.
  The update between two rounds needs the table bit at the chosen point, which the scan state of Pnp3385 does not
  hold. The state stT bc by y C it t is that state with a tail t behind the items; with t = enc bb [] it has a sixth
  field bb. The fields 0 to 4 read as before whatever the tail (fS_stT), so the parts of stepH (the candidate, its
  count, the new best count and point) are reused. stepH6 also sets the sixth field to the current table bit when the
  new candidate wins and keeps it otherwise. Under NPinP (a theorem hypothesis, never an axiom) it is one program on
  step inputs (cf_stepH6), with the value stepH6_val.
    * stT, fS_stT, candS_valT, StIn6, cf_cntS6, newBB, stepH6, cf_stepH6, stepH6_val.
  CIC dependence: none.
-/
import found.Sl3385
import found.Pnp3614
namespace Found.Sl3436
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp614 (cList)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id)
open Found.Owf274 (cf_cons2)
open Found.Pnp241 (selE)
open Found.Pnp1010 (cf_sel)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2181 (fldT cf_fldT fldT_enc0 fldT_encS)
open Found.Pnp3035 (NPinP)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Pnp3614 (CandIn cntC cf_cntC cntC_val)
open Found.Pnp3384 (nxR cf_nxR)
open Found.Pnp3112 (seedL)
open Found.Pnp2646 (cntB)
open Found.Sl3385 (fS cf_fS candS cf_candS cntS bcS newC newB sel_cond)

/-- the scan state with a tail behind the items. -/
def stT (bc : Nat) (by_ y C it t : List Bool) : List Bool := enc (tr bc) (enc by_ (enc y (enc C (enc it t))))

theorem fS_stT (b : Bool) (bc : Nat) (by_ y C it t : List Bool) :
    fS 0 (b :: stT bc by_ y C it t) = tr bc /\ fS 1 (b :: stT bc by_ y C it t) = by_ /\ fS 2 (b :: stT bc by_ y C it t) = y /\
    fS 3 (b :: stT bc by_ y C it t) = C /\ fS 4 (b :: stT bc by_ y C it t) = it := by
  have d : dp 1 (b :: stT bc by_ y C it t) = stT bc by_ y C it t := Found.Pnp2188.dp1c b _
  unfold fS
  rw [d]
  exact ⟨fldT_enc0 _ _, (fldT_encS 0 _ _).trans (fldT_enc0 _ _),
    (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)),
    (fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))),
    (fldT_encS 3 _ _).trans ((fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))))⟩

theorem fS5 (b : Bool) (bc : Nat) (by_ y C it bb : List Bool) : fS 5 (b :: stT bc by_ y C it (enc bb [])) = bb := by
  have d : dp 1 (b :: stT bc by_ y C it (enc bb [])) = stT bc by_ y C it (enc bb []) := Found.Pnp2188.dp1c b _
  unfold fS
  rw [d]
  exact (fldT_encS 4 _ _).trans ((fldT_encS 3 _ _).trans ((fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans
    ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)))))

theorem candS_valT (b : Bool) (bc : Nat) (by_ y C it t : List Bool) :
    candS (b :: stT bc by_ y C it t) = enc C (enc (enc y [b]) (enc it [])) := by
  have h := fS_stT b bc by_ y C it t
  have e : tk 1 (b :: stT bc by_ y C it t) = [b] := Found.Pnp2188.tk1c b _
  unfold candS
  rw [h.2.2.2.1, h.2.2.1, h.2.2.2.2, e]

/-- a step input with the sixth field. -/
def StIn6 (z : List Bool) : Prop :=
  Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat => Exists fun hh : Nat => Exists fun M : Nat =>
  Exists fun g : Nat -> List (List Bool) => Exists fun P : List (Prod (List Bool) Bool) =>
  Exists fun b : Bool => Exists fun bc : Nat => Exists fun by_ : List Bool => Exists fun y : List Bool =>
  Exists fun bb : List Bool =>
    z = b :: stT bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc bb [])

theorem cf_cntS6 (hp : NPinP) : CompF StIn6 cntS :=
  cf_comp StIn6 CandIn candS cntC (cf_mono _ _ _ cf_candS (fun _ _ => True.intro)) (cf_cntC hp) (fun z hz => by
    have ⟨n, L, l, hh, M, g, P, b, bc, by_, y, bb, h⟩ := hz
    rw [h, candS_valT]
    exact ⟨n, L, l, hh, M, g, P, y, b, rfl⟩)

theorem cf_bcS6 : CompF StIn6 (fun z => tr (bcS z)) :=
  cf_mono _ _ _ (cf_lenOf _ (fS 0) (cf_fS 0)) (fun _ _ => True.intro)

theorem cf_cntN6 (hp : NPinP) : CompF StIn6 (fun z => tr (cntS z).length) := cf_lenOf _ cntS (cf_cntS6 hp)

/-- the new table bit of the best point. -/
def newBB (z : List Bool) : List Bool := selE (fS 5 z) (tk 1 z) (bcS z) (cntS z).length

theorem cf_newC6 (hp : NPinP) : CompF StIn6 newC :=
  cf_sel StIn6 _ _ bcS (fun z => (cntS z).length) (cf_mono _ _ _ (cf_fS 0) (fun _ _ => True.intro)) (cf_cntS6 hp)
    cf_bcS6 (cf_cntN6 hp)

theorem cf_newB6 (hp : NPinP) : CompF StIn6 newB :=
  cf_sel StIn6 _ _ bcS (fun z => (cntS z).length) (cf_mono _ _ _ (cf_fS 1) (fun _ _ => True.intro))
    (cf_mono _ _ _ (cf_fS 2) (fun _ _ => True.intro)) cf_bcS6 (cf_cntN6 hp)

theorem cf_newBB (hp : NPinP) : CompF StIn6 newBB :=
  cf_sel StIn6 _ _ bcS (fun z => (cntS z).length) (cf_mono _ _ _ (cf_fS 5) (fun _ _ => True.intro))
    (cf_mono _ _ _ (Found.Pnp2445.cf_tkK 1 _ (cf_id _)) (fun _ _ => True.intro)) cf_bcS6 (cf_cntN6 hp)

/-- **one scan step that keeps the table bit of the best point.** -/
def stepH6 (z : List Bool) : List Bool :=
  enc (newC z) (enc (newB z) (enc (nxR (fS 2 z)) (enc (fS 3 z) (enc (fS 4 z) (enc (newBB z) [])))))

theorem cf_stepH6 (hp : NPinP) : CompF StIn6 stepH6 := by
  have cN := Found.Owf222.cf_nil StIn6
  have m := fun (i : Nat) => cf_mono _ StIn6 _ (cf_fS i) (fun _ _ => True.intro)
  exact cf_cons2 _ _ _ (cf_newC6 hp) (cf_cons2 _ _ _ (cf_newB6 hp) (cf_cons2 _ _ _
    (cf_mono _ _ _ (Found.Pnp3127.cf_c (fS 2) nxR (cf_fS 2) cf_nxR) (fun _ _ => True.intro))
    (cf_cons2 _ _ _ (m 3) (cf_cons2 _ _ _ (m 4) (cf_cons2 _ _ _ (cf_newBB hp) cN)))))

/-- **the value of a step.** -/
theorem stepH6_val (n L l hh M : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (b : Bool) (bc : Nat)
    (by_ y bb : List Bool) :
    stepH6 (b :: stT bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc bb [])) =
      stT (cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M))
          (cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) by_ y)
          (nxR y) (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M))
          (enc (cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) bb [b]) []) := by
  have h := fS_stT b bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc bb [])
  have h5 := fS5 b bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) bb
  have e : tk 1 (b :: stT bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc bb [])) = [b] := Found.Pnp2188.tk1c b _
  have hc : cntS (b :: stT bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc bb [])) = tr (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) := by
    unfold cntS
    rw [candS_valT, cntC_val]
  have hb : bcS (b :: stT bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc bb [])) = bc := by
    unfold bcS
    rw [h.1, tr_len]
  unfold stepH6 newC newB newBB
  rw [hc, hb, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h5, e, tr_len, sel_cond, sel_cond, sel_cond]
  cases Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) with
  | true => rfl
  | false => rfl

end Found.Sl3436

#print axioms Found.Sl3436.fS_stT
#print axioms Found.Sl3436.fS5
#print axioms Found.Sl3436.candS_valT
#print axioms Found.Sl3436.cf_cntS6
#print axioms Found.Sl3436.cf_bcS6
#print axioms Found.Sl3436.cf_cntN6
#print axioms Found.Sl3436.cf_newC6
#print axioms Found.Sl3436.cf_newB6
#print axioms Found.Sl3436.cf_newBB
#print axioms Found.Sl3436.cf_stepH6
#print axioms Found.Sl3436.stepH6_val
