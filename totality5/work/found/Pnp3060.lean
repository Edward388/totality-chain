/-
  T330 piece 3060. found/Pnp3060 -- H67 route (i), MagU piece MU3c-4: the piece of one candidate. The outer map runs
  over candidates y with context c = enc S c0, S the coded seed list. The rewiring inner w = enc (enc c0 y) (enc S [])
  reads c0, y and S with the total projections fET, sET (cf_inner), and is the input form of the answer program ansC
  of Pnp3056 (inner_val). The candidate piece candP puts the answer code next to the point code Pt y (cf_candP), and on
  enc (enc S c0) (enc y []) it is the piece of the VL pair (answers of y, point of y) (candP_val).
    * inner, inner_val, cf_inner, candP, cf_candP, candP_val.
  CIC dependence: none.
-/
import found.Pnp3058
import found.Pnp261
import found.Pnp2181
namespace Found.Pnp3060
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp614 (cList)
open Found.Pnp3037 (mapB)
open Found.Pnp3056 (ansC ansC_val)
open Found.Pnp3058 (cf_pairP)

/-- the input of the answer program for the candidate in w. -/
def inner (w : List Bool) : List Bool := enc (enc (sET (fET w)) (fET (sET w))) (enc (fET (fET w)) [])

theorem inner_val (S c0 y : List Bool) : inner (enc (enc S c0) (enc y [])) = enc (enc c0 y) (enc S []) := by
  show enc (enc (sET (fET (enc (enc S c0) (enc y [])))) (fET (sET (enc (enc S c0) (enc y []))))) (enc (fET (fET (enc (enc S c0) (enc y [])))) []) = _
  rw [fET_enc, sET_enc, fET_enc, sET_enc, fET_enc]

theorem cf_fs : CompF (fun _ => True) (fun w => fET (sET w)) :=
  cf_comp _ _ sET fET cf_sET cf_fET (fun _ _ => True.intro)
theorem cf_sf : CompF (fun _ => True) (fun w => sET (fET w)) :=
  cf_comp _ _ fET sET cf_fET cf_sET (fun _ _ => True.intro)
theorem cf_ff : CompF (fun _ => True) (fun w => fET (fET w)) :=
  cf_comp _ _ fET fET cf_fET cf_fET (fun _ _ => True.intro)

theorem cf_inner : CompF (fun _ => True) inner :=
  cf_cons2 _ _ _ (cf_cons2 _ _ _ cf_sf cf_fs) (cf_cons2 _ _ _ cf_ff (cf_const _ []))

/-- the piece of one candidate: (answer code, point code). -/
def candP (qf Pt : List Bool -> List Bool) (w : List Bool) : List Bool :=
  enc (enc (ansC qf (inner w)) (Pt (fET (sET w)))) []

theorem cf_candP (qf Pt : List Bool -> List Bool) (D : List Bool -> Prop) (cA : CompF D (ansC qf))
    (cPt : CompF (fun _ => True) Pt) :
    CompF (fun w => D (inner w)) (candP qf Pt) :=
  cf_pairP _ _ _ (cf_comp _ D inner (ansC qf) (Found.Owf219.cf_mono _ _ inner cf_inner (fun _ _ => True.intro)) cA
      (fun _ h => h))
    (cf_comp _ _ (fun w => fET (sET w)) Pt (Found.Owf219.cf_mono _ _ (fun w => fET (sET w)) cf_fs (fun _ _ => True.intro)) cPt
      (fun _ _ => True.intro))

/-- **the value: the piece of the pair (answers of y, point of y).** -/
theorem candP_val (qf Pt : List Bool -> List Bool) (pv : List Bool -> V) (hPt : forall y, Pt y = cV (pv y))
    (c0 y : List Bool) (xs : List (List Bool)) :
    candP qf Pt (enc (enc (cList (fun x => x) xs) c0) (enc y [])) =
      enc (cV (.cons (vc (.list .bool) (mapB (fun x => Found.Pnp2676.HitL (qf (enc (enc c0 y) (enc x [])))) xs)) (pv y))) [] := by
  show enc (enc (ansC qf (inner _)) (Pt (fET (sET (enc (enc (cList (fun x => x) xs) c0) (enc y [])))))) [] = _
  rw [inner_val, ansC_val, sET_enc, fET_enc, hPt]
  rfl

end Found.Pnp3060

#print axioms Found.Pnp3060.inner_val
#print axioms Found.Pnp3060.cf_fs
#print axioms Found.Pnp3060.cf_sf
#print axioms Found.Pnp3060.cf_ff
#print axioms Found.Pnp3060.cf_inner
#print axioms Found.Pnp3060.cf_candP
#print axioms Found.Pnp3060.candP_val
