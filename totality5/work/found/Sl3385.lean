/-
  T330 generated piece Sl3385 (gen_seedless.py from found/Pnp3385, seedless count of Pnp3613/Pnp3614). found/Sl3385 -- H67 route (i), near-linear decider, step (c4g-2): one scan step as one program.
  The scan state is stS bc by y C it = enc (tr bc) (enc by (enc y (enc C (enc it [])))): the best count and point so far,
  the current point, the shared context and the coded seed items. The loop of Pnp3366 feeds the next table bit b in front
  of the state. stepH reads the state, builds the candidate input of (y, b) and counts it with cntC of Pnp3382, keeps the
  old best when its count is at most the new one (as pickA does), and moves to the next point with nxR of Pnp3384.
  Under NPinP (a theorem hypothesis, never an axiom) it is one program on step inputs (cf_stepH), and on a step input it
  gives the state with the chosen best and the next point (stepH_val).
    * sel_cond, stS, fS, candS, cf_fS, cf_candS, candS_val, StIn, cntS, cf_cntS, bcS, cf_bcS, newC, newB, cf_newC,
      cf_newB, stepH, cf_stepH, stepH_val.
  CIC dependence: none.
-/
import found.Pnp3382
import found.Pnp3384
import found.Pnp2445
import found.Pnp992
import found.Pnp3614
namespace Found.Sl3385
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp614 (cList)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id)
open Found.Owf274 (cf_cons2)
open Found.Pnp241 (selE sel_le sel_gt)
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

theorem sel_cond (X Y : List Bool) (x k : Nat) : selE X Y x k = cond (Nat.ble x k) X Y := by
  cases Nat.lt_or_ge k x with
  | inl h => rw [sel_gt X Y x k h, Found.Pnp992.ble_false x k h]; rfl
  | inr h => rw [sel_le X Y x k h, Nat.ble_eq_true_of_le h]; rfl

/-- the scan state. -/
def stS (bc : Nat) (by_ y C it : List Bool) : List Bool := enc (tr bc) (enc by_ (enc y (enc C (enc it []))))

/-- field i of the state behind the bit. -/
def fS (i : Nat) (z : List Bool) : List Bool := fldT i (dp 1 z)

theorem cf_fS (i : Nat) : CompF (fun _ => True) (fS i) :=
  Found.Pnp3127.cf_c (fun z => dp 1 z) (fldT i) (Found.Pnp2445.cf_dpK 1 _ (cf_id _)) (cf_fldT i)

/-- the candidate input of the current point and the bit. -/
def candS (z : List Bool) : List Bool := enc (fS 3 z) (enc (enc (fS 2 z) (tk 1 z)) (enc (fS 4 z) []))

theorem cf_candS : CompF (fun _ => True) candS := by
  have cN := Found.Owf222.cf_nil (fun _ : List Bool => True)
  exact cf_cons2 _ _ _ (cf_fS 3) (cf_cons2 _ _ _ (cf_cons2 _ _ _ (cf_fS 2) (Found.Pnp2445.cf_tkK 1 _ (cf_id _)))
    (cf_cons2 _ _ _ (cf_fS 4) cN))

theorem fS_st (b : Bool) (bc : Nat) (by_ y C it : List Bool) :
    fS 0 (b :: stS bc by_ y C it) = tr bc /\ fS 1 (b :: stS bc by_ y C it) = by_ /\ fS 2 (b :: stS bc by_ y C it) = y /\
    fS 3 (b :: stS bc by_ y C it) = C /\ fS 4 (b :: stS bc by_ y C it) = it := by
  have d : dp 1 (b :: stS bc by_ y C it) = stS bc by_ y C it := Found.Pnp2188.dp1c b _
  unfold fS
  rw [d]
  exact ⟨fldT_enc0 _ _, (fldT_encS 0 _ _).trans (fldT_enc0 _ _),
    (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)),
    (fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))),
    (fldT_encS 3 _ _).trans ((fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))))⟩

theorem candS_val (b : Bool) (bc : Nat) (by_ y C it : List Bool) :
    candS (b :: stS bc by_ y C it) = enc C (enc (enc y [b]) (enc it [])) := by
  have h := fS_st b bc by_ y C it
  have t : tk 1 (b :: stS bc by_ y C it) = [b] := Found.Pnp2188.tk1c b _
  unfold candS
  rw [h.2.2.2.1, h.2.2.1, h.2.2.2.2, t]

/-- a step input. -/
def StIn (z : List Bool) : Prop :=
  Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat => Exists fun hh : Nat => Exists fun M : Nat =>
  Exists fun g : Nat -> List (List Bool) => Exists fun P : List (Prod (List Bool) Bool) =>
  Exists fun b : Bool => Exists fun bc : Nat => Exists fun by_ : List Bool => Exists fun y : List Bool =>
    z = b :: stS bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M))

/-- the count of the candidate. -/
def cntS (z : List Bool) : List Bool := cntC (candS z)

theorem cf_cntS (hp : NPinP) : CompF StIn cntS :=
  cf_comp StIn CandIn candS cntC (cf_mono _ _ _ cf_candS (fun _ _ => True.intro)) (cf_cntC hp) (fun z hz => by
    have ⟨n, L, l, hh, M, g, P, b, bc, by_, y, h⟩ := hz
    rw [h, candS_val]
    exact ⟨n, L, l, hh, M, g, P, y, b, rfl⟩)

/-- the best count so far, as a number. -/
def bcS (z : List Bool) : Nat := (fS 0 z).length

theorem cf_bcS : CompF StIn (fun z => tr (bcS z)) :=
  cf_mono _ _ _ (cf_lenOf _ (fS 0) (cf_fS 0)) (fun _ _ => True.intro)

theorem cf_cntN (hp : NPinP) : CompF StIn (fun z => tr (cntS z).length) := cf_lenOf _ cntS (cf_cntS hp)

/-- the new best count and point. -/
def newC (z : List Bool) : List Bool := selE (fS 0 z) (cntS z) (bcS z) (cntS z).length
def newB (z : List Bool) : List Bool := selE (fS 1 z) (fS 2 z) (bcS z) (cntS z).length

theorem cf_newC (hp : NPinP) : CompF StIn newC :=
  cf_sel StIn _ _ bcS (fun z => (cntS z).length) (cf_mono _ _ _ (cf_fS 0) (fun _ _ => True.intro)) (cf_cntS hp)
    cf_bcS (cf_cntN hp)

theorem cf_newB (hp : NPinP) : CompF StIn newB :=
  cf_sel StIn _ _ bcS (fun z => (cntS z).length) (cf_mono _ _ _ (cf_fS 1) (fun _ _ => True.intro))
    (cf_mono _ _ _ (cf_fS 2) (fun _ _ => True.intro)) cf_bcS (cf_cntN hp)

/-- **one scan step.** -/
def stepH (z : List Bool) : List Bool :=
  enc (newC z) (enc (newB z) (enc (nxR (fS 2 z)) (enc (fS 3 z) (enc (fS 4 z) []))))

theorem cf_stepH (hp : NPinP) : CompF StIn stepH := by
  have cN := Found.Owf222.cf_nil StIn
  have m := fun (i : Nat) => cf_mono _ StIn _ (cf_fS i) (fun _ _ => True.intro)
  exact cf_cons2 _ _ _ (cf_newC hp) (cf_cons2 _ _ _ (cf_newB hp) (cf_cons2 _ _ _
    (cf_mono _ _ _ (Found.Pnp3127.cf_c (fS 2) nxR (cf_fS 2) cf_nxR) (fun _ _ => True.intro))
    (cf_cons2 _ _ _ (m 3) (cf_cons2 _ _ _ (m 4) cN))))

/-- **the value of a step: keep the old best when its count is at most the new count.** -/
theorem stepH_val (n L l hh M : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (b : Bool) (bc : Nat)
    (by_ y : List Bool) :
    stepH (b :: stS bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M))) =
      stS (cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) bc
            (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M))
          (cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) by_ y)
          (nxR y) (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) := by
  have h := fS_st b bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M))
  have hc : cntS (b :: stS bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M))) =
      tr (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) := by
    unfold cntS
    rw [candS_val, cntC_val]
  have hb : bcS (b :: stS bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M))) = bc := by
    unfold bcS
    rw [h.1, tr_len]
  unfold stepH newC newB
  rw [hc, hb, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, tr_len, sel_cond, sel_cond]
  cases Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) with
  | true => rfl
  | false => rfl

end Found.Sl3385

#print axioms Found.Sl3385.sel_cond
#print axioms Found.Sl3385.cf_fS
#print axioms Found.Sl3385.cf_candS
#print axioms Found.Sl3385.fS_st
#print axioms Found.Sl3385.candS_val
#print axioms Found.Sl3385.cf_cntS
#print axioms Found.Sl3385.cf_bcS
#print axioms Found.Sl3385.cf_cntN
#print axioms Found.Sl3385.cf_newC
#print axioms Found.Sl3385.cf_newB
#print axioms Found.Sl3385.cf_stepH
#print axioms Found.Sl3385.stepH_val
