/-
  T330 piece 3108. found/Pnp3108 -- H67 route (i), MagU piece MU3c-25h: the point list kept in reverse, and one round
  matched to one round of the decider.
  The point type is a list of points kept newest first. The point of candidate y' in the context of the current value
  y is pnt y' put in front of the point list y.2 (ptL). Its code is one enc away from the context, so the program
  PtL w = enc (Q (sET w)) (sET (fET (fET w))) computes it (cf_PtL) and codes ptL on every context of a real value
  code (PtL_law). Reading the list back to front (revL) one round of the loop appends the chosen point
  (outR2_rev), so if the chosen point depends only on the point list read back to front, one round of the loop is one
  round of the decider (round_match) and j rounds of the loop are j rounds iterP of Pnp2638 (loop_rounds).
    * revL, ptL, PtL, cf_PtL, PtL_law, outR2_rev, round_match, loop_rounds.
  CIC dependence: none.
-/
import found.Pnp3105
import found.Pnp3100
namespace Found.Pnp3108
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp614 (cList)
open Found.Pnp2636 (amin)
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC decC_ok)
open Found.Pnp3100 (cntOf outR_pick)
open Found.Pnp3105 (Fr2 outR2 outR2_eq loop_iterP2)

variable {P : Ty}

/-- a list read back to front. -/
def revL {X : Type} : List X -> List X
  | [] => []
  | a :: l => revL l ++ [a]

/-- the point of candidate y' in the context w = enc (enc (code of y) cR) y': pnt y' in front of y's point list. -/
def ptL (pnt : List Bool -> Ty.D P) (w : List Bool) : Ty.D (.list P) :=
  (pnt (sET w) :: (decC (CT (.list P)) (fET (fET w))).2 : List (Ty.D P))

/-- the point program. -/
def PtL (Q : List Bool -> List Bool) (w : List Bool) : List Bool :=
  enc (Q (sET w)) (sET (fET (fET w)))

theorem cf_PtL (Q : List Bool -> List Bool) (cQ : CompF (fun _ => True) Q) : CompF (fun _ => True) (PtL Q) :=
  cf_cons2 (fun _ => True) (fun w => Q (sET w)) (fun w => sET (fET (fET w)))
    (cf_comp _ _ sET Q cf_sET cQ (fun _ _ => True.intro))
    (cf_comp _ _ (fun w => fET (fET w)) sET (cf_comp _ _ fET fET cf_fET cf_fET (fun _ _ => True.intro)) cf_sET
      (fun _ _ => True.intro))

/-- **the point program codes the point on every context of a real value code.** -/
theorem PtL_law (Q : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (hQ : forall y, Q y = cV (vc P (pnt y)))
    (y : Ty.D (CT (.list P))) (cR y' : List Bool) :
    PtL Q (enc (enc (cV (vc (CT (.list P)) y)) cR) y') = cV (vc (.list P) (ptL pnt (enc (enc (cV (vc (CT (.list P)) y)) cR) y'))) := by
  unfold PtL ptL
  rw [sET_enc, fET_enc, fET_enc, decC_ok, hQ]
  show enc (cV (vc P (pnt y'))) (sET (enc (cV (vc .nat y.1)) (cV (vc (.list P) y.2)))) = _
  rw [sET_enc]
  rfl

/-- **one round of the loop puts the chosen point in front.** -/
theorem outR2_rev (qf : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (xs ys : List (List Bool)) (cR d : List Bool)
    (hne : ys ≠ []) (y : Ty.D (CT (.list P))) :
    (outR2 qf (ptL pnt) xs ys cR y).2 =
      pnt (amin (cntOf qf (enc (cV (vc (CT (.list P)) y)) cR) xs) d ys) :: y.2 := by
  rw [outR2_eq, outR_pick qf _ xs ys cR y d hne]
  show (pnt (sET (enc (enc (cV (vc (CT (.list P)) y)) cR) (amin (cntOf qf (enc (cV (vc (CT (.list P)) y)) cR) xs) d ys))) ::
    (decC (CT (.list P)) (fET (fET (enc (enc (cV (vc (CT (.list P)) y)) cR)
      (amin (cntOf qf (enc (cV (vc (CT (.list P)) y)) cR) xs) d ys))))).2 : List (Ty.D P)) = _
  rw [sET_enc, fET_enc, fET_enc, decC_ok]

/-- **one round of the loop is one round of the decider.** -/
theorem round_match (qf : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (xs ys : List (List Bool)) (cR d : List Bool)
    (hne : ys ≠ []) (step : List (Ty.D P) -> Ty.D P)
    (hst : forall y : Ty.D (CT (.list P)), pnt (amin (cntOf qf (enc (cV (vc (CT (.list P)) y)) cR) xs) d ys) = step (revL y.2))
    (y : Ty.D (CT (.list P))) :
    revL (outR2 qf (ptL pnt) xs ys cR y).2 = revL y.2 ++ [step (revL y.2)] := by
  rw [outR2_rev qf pnt xs ys cR d hne y, ← hst y]
  rfl

/-- **j rounds of the loop are j rounds of the decider.** -/
theorem loop_rounds (qf : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (xs ys : List (List Bool)) (cR d : List Bool)
    (hne : ys ≠ []) (step : List (Ty.D P) -> Ty.D P)
    (hst : forall y : Ty.D (CT (.list P)), pnt (amin (cntOf qf (enc (cV (vc (CT (.list P)) y)) cR) xs) d ys) = step (revL y.2))
    (j : Nat) (y : Ty.D (CT (.list P))) :
    revL (decC (CT (.list P)) (ptOf (iterL (stepR (Fr2 qf (ptL pnt))) j
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT (.list P)) y)))))).2 =
      iterP step j (revL y.2) :=
  loop_iterP2 qf (ptL pnt) xs ys cR (fun v => revL v.2) step (round_match qf pnt xs ys cR d hne step hst) j y

end Found.Pnp3108

#print axioms Found.Pnp3108.cf_PtL
#print axioms Found.Pnp3108.PtL_law
#print axioms Found.Pnp3108.outR2_rev
#print axioms Found.Pnp3108.round_match
#print axioms Found.Pnp3108.loop_rounds
