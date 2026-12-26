/-
  T330 piece 3111. found/Pnp3111 -- H67 route (i), MagU piece MU3c-27a: queries that ignore the count.
  dropC rewrites a query input enc (enc (enc (code of y) cR) y') (enc x []) to the same input with the code of y
  replaced by the code of its point list y.2 (dropC_val), by first and second parts only, so it is one program
  (cf_dropC). A query q read through dropC (qfL q = q o dropC) therefore never sees the count y.1, which is the
  condition QIgn of Pnp3109 (qIgn_L), and it is one program when q is (cf_qfL). With Pnp3109 the loop with these
  queries computes iterP rounds with no assumption on the queries (loop_rounds_L).
    * dropC, dropC_val, cf_dropC, qfL, qIgn_L, cf_qfL, loop_rounds_L.
  CIC dependence: none.
-/
import found.Pnp3109
namespace Found.Pnp3111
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
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3109 (QIgn stepOf loop_rounds_q)

variable {P : Ty}

/-- the query input with the count of the current value dropped. -/
def dropC (w : List Bool) : List Bool :=
  enc (enc (enc (sET (fET (fET (fET w)))) (sET (fET (fET w)))) (sET (fET w))) (sET w)

theorem dropC_val (y : Ty.D (CT (.list P))) (cR y' x : List Bool) :
    dropC (enc (enc (enc (cV (vc (CT (.list P)) y)) cR) y') (enc x [])) =
      enc (enc (enc (cV (vc (.list P) y.2)) cR) y') (enc x []) := by
  unfold dropC
  rw [fET_enc, fET_enc, fET_enc, sET_enc, sET_enc, sET_enc]
  show enc (enc (enc (sET (enc (cV (vc .nat y.1)) (cV (vc (.list P) y.2)))) cR) y') (enc x []) = _
  rw [sET_enc]

theorem cf_ff : CompF (fun _ => True) (fun w => fET (fET w)) := cf_comp _ _ fET fET cf_fET cf_fET (fun _ _ => True.intro)
theorem cf_fff : CompF (fun _ => True) (fun w => fET (fET (fET w))) :=
  cf_comp _ _ (fun w => fET (fET w)) fET cf_ff cf_fET (fun _ _ => True.intro)

theorem cf_dropC : CompF (fun _ => True) dropC :=
  cf_cons2 _ _ _
    (cf_cons2 _ _ _
      (cf_cons2 _ _ _ (cf_comp _ _ (fun w => fET (fET (fET w))) sET cf_fff cf_sET (fun _ _ => True.intro))
        (cf_comp _ _ (fun w => fET (fET w)) sET cf_ff cf_sET (fun _ _ => True.intro)))
      (cf_comp _ _ fET sET cf_fET cf_sET (fun _ _ => True.intro)))
    cf_sET

/-- a query read through dropC. -/
def qfL (q : List Bool -> List Bool) (w : List Bool) : List Bool := q (dropC w)

/-- **queries read through dropC ignore the count.** -/
theorem qIgn_L (q : List Bool -> List Bool) (cR : List Bool) : QIgn (P := P) (qfL q) cR :=
  fun y1 y2 he y' x => by
    show q (dropC _) = q (dropC _)
    rw [dropC_val y1, dropC_val y2, he]

theorem cf_qfL (q : List Bool -> List Bool) (D : List Bool -> Prop) (cq : CompF D q) :
    CompF (fun w => D (dropC w)) (qfL q) :=
  cf_comp _ D dropC q (Found.Owf219.cf_mono _ _ dropC cf_dropC (fun _ _ => True.intro)) cq (fun _ h => h)

/-- **with queries read through dropC the loop computes iterP rounds.** -/
theorem loop_rounds_L (q : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (xs ys : List (List Bool)) (cR d : List Bool)
    (hne : ys ≠ []) (j : Nat) (y : Ty.D (CT (.list P))) :
    revL (decC (CT (.list P)) (ptOf (iterL (stepR (Fr2 (qfL q) (ptL pnt))) j
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT (.list P)) y)))))).2 =
      iterP (stepOf (qfL q) pnt xs ys cR d) j (revL y.2) :=
  loop_rounds_q (qfL q) pnt xs ys cR d hne (qIgn_L q cR) j y

end Found.Pnp3111

#print axioms Found.Pnp3111.dropC_val
#print axioms Found.Pnp3111.cf_ff
#print axioms Found.Pnp3111.cf_fff
#print axioms Found.Pnp3111.cf_dropC
#print axioms Found.Pnp3111.qIgn_L
#print axioms Found.Pnp3111.cf_qfL
#print axioms Found.Pnp3111.loop_rounds_L
