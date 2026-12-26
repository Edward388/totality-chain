/-
  T330 piece 3101. found/Pnp3101 -- H67 route (i), MagU piece MU3c-25a: candidates whose point sees the context.
  candP2 qf Pt is the candidate step of Pnp3060 with the point computed from the context and the candidate string
  together: on w = enc (enc S c0) (enc y []) it gives (answers, Pt (enc c0 y)) (candP2_val, by inner_val). It is one
  program when the answer step and Pt are (cf_candP2). This lets the point of a candidate be the current point list
  with y appended, which the plain candP cannot express.
    * candP2, candP2_val, cf_candP2.
  CIC dependence: none.
-/
import found.Pnp3100
namespace Found.Pnp3101
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp3056 (ansC)
open Found.Pnp3060 (inner inner_val cf_inner)

/-- the candidate step with a context-aware point. -/
def candP2 (qf Pt : List Bool -> List Bool) (w : List Bool) : List Bool :=
  enc (enc (ansC qf (inner w)) (Pt (fET (inner w)))) []

theorem candP2_val (qf Pt : List Bool -> List Bool) (S c0 y : List Bool) :
    candP2 qf Pt (enc (enc S c0) (enc y [])) = enc (enc (ansC qf (enc (enc c0 y) (enc S []))) (Pt (enc c0 y))) [] := by
  show enc (enc (ansC qf (inner (enc (enc S c0) (enc y [])))) (Pt (fET (inner (enc (enc S c0) (enc y [])))))) [] = _
  rw [inner_val, fET_enc]

/-- **the context-aware candidate step is one program.** -/
theorem cf_candP2 (qf Pt : List Bool -> List Bool) (D : List Bool -> Prop) (cA : CompF D (ansC qf))
    (cPt : CompF (fun _ => True) Pt) : CompF (fun w => D (inner w)) (candP2 qf Pt) :=
  Found.Pnp3058.cf_pairP _ _ _ (cf_comp _ D inner (ansC qf) (cf_mono _ _ inner cf_inner (fun _ _ => True.intro)) cA (fun _ h => h))
    (cf_comp _ _ (fun w => fET (inner w)) Pt
      (cf_mono _ _ (fun w => fET (inner w)) (cf_comp _ _ inner fET cf_inner Found.Pnp261.cf_fET (fun _ _ => True.intro))
        (fun _ _ => True.intro)) cPt (fun _ _ => True.intro))

end Found.Pnp3101

#print axioms Found.Pnp3101.candP2_val
#print axioms Found.Pnp3101.cf_candP2
