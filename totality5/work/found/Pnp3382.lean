/-
  T330 piece 3382. found/Pnp3382 -- H67 route (i), near-linear decider, step (c4f): one candidate's count as one program.
  A candidate input holds the shared context of the pair list P, the pair code enc y [b] of the candidate, and the coded
  seed items: enc (cSP ... P) (enc (enc y [b]) (enc (cList (seedL itemM M)) [])). The map bldC moves the pair into the
  context with addP of Pnp3381 and keeps the items, and the yes-count program cnt2 of Pnp3377 runs on the result. Under
  NPinP (a theorem hypothesis, never an axiom) this is one program on candidate inputs (cf_cntC), and its value is the
  candidate's count cntB (ansP ... (P ++ [(y, b)])) M in unary (cntC_val).
    * bldC, cf_bldC, bldC_val, CandIn, cntC, cf_cntC, cntC_val.
  CIC dependence: none.
-/
import found.Pnp3381
namespace Found.Pnp3382
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp)
open Found.Owf274 (cf_cons2)
open Found.Pnp2181 (fldT cf_fldT fldT_enc0 fldT_encS)
open Found.Pnp3035 (NPinP)
open Found.Pnp3377 (cnt2 cf_cnt2 DE2 Cc2 hE2)
open Found.Pnp3379 (cSP itemM cnt2_key rm_key)
open Found.Pnp3381 (addP cf_addP addP_val)
open Found.Pnp3112 (seedL)
open Found.Pnp2646 (cntB)

/-- move the candidate's pair into the context, keep the items. -/
def bldC (e : List Bool) : List Bool := enc (addP (enc (fldT 0 e) (enc (fldT 1 e) []))) (enc (fldT 2 e) [])

theorem cf_bldC : CompF (fun _ => True) bldC := by
  have cN := Found.Owf222.cf_nil (fun _ : List Bool => True)
  have cI : CompF (fun _ => True) (fun e => enc (fldT 0 e) (enc (fldT 1 e) [])) :=
    cf_cons2 _ _ _ (cf_fldT 0) (cf_cons2 _ _ _ (cf_fldT 1) cN)
  exact cf_cons2 _ _ _ (Found.Pnp3127.cf_c _ addP cI cf_addP) (cf_cons2 _ _ _ (cf_fldT 2) cN)

theorem bldC_val (C pc it : List Bool) : bldC (enc C (enc pc (enc it []))) = enc (addP (enc C (enc pc []))) (enc it []) := by
  have c0 : fldT 0 (enc C (enc pc (enc it []))) = C := fldT_enc0 _ _
  have c1 : fldT 1 (enc C (enc pc (enc it []))) = pc := (fldT_encS 0 _ _).trans (fldT_enc0 _ _)
  have c2 : fldT 2 (enc C (enc pc (enc it []))) = it := (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))
  unfold bldC
  rw [c0, c1, c2]

/-- a candidate input. -/
def CandIn (e : List Bool) : Prop :=
  Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat => Exists fun hh : Nat => Exists fun M : Nat =>
  Exists fun g : Nat -> List (List Bool) => Exists fun P : List (Prod (List Bool) Bool) =>
  Exists fun y : List Bool => Exists fun b : Bool =>
    e = enc (cSP n L l hh P) (enc (enc y [b]) (enc (cList (fun x => x) (seedL (itemM L l g) M)) []))

/-- the count of one candidate. -/
def cntC (e : List Bool) : List Bool := cnt2 (bldC e)

/-- **under NPinP, the count of a candidate is one program.** -/
theorem cf_cntC (hp : NPinP) : CompF CandIn cntC :=
  cf_comp CandIn _ bldC cnt2 (Found.Owf219.cf_mono _ _ _ cf_bldC (fun _ _ => True.intro)) (cf_cnt2 hp (.c 1)) (fun e he => by
    have ⟨n, L, l, hh, M, g, P, y, b, h⟩ := he
    rw [h, bldC_val, addP_val]
    exact rm_key n L l M hh g (P ++ [(y, b)]))

/-- **its value is the candidate's count in unary.** -/
theorem cntC_val (n L l hh M : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (y : List Bool) (b : Bool) :
    cntC (enc (cSP n L l hh P) (enc (enc y [b]) (enc (cList (fun x => x) (seedL (itemM L l g) M)) []))) =
      tr (cntB (Found.Pnp3370.ansP n L l M hh g (P ++ [(y, b)])) M) := by
  unfold cntC
  rw [bldC_val, addP_val]
  exact cnt2_key n L l M hh g (P ++ [(y, b)])

end Found.Pnp3382

#print axioms Found.Pnp3382.cf_bldC
#print axioms Found.Pnp3382.bldC_val
#print axioms Found.Pnp3382.cf_cntC
#print axioms Found.Pnp3382.cntC_val
