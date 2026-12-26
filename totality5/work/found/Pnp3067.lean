/-
  T330 piece 3067. found/Pnp3067 -- H67 route (i), MagU piece MU3c-8: the state step between rounds.
  The round input keeps the current point inside its context: z = enc (enc X (enc Yc cR)) Tl, with X the seed code, Yc
  the code of the current point, cR the rest of the context and Tl the candidate part. ptOf reads Yc (ptOf_val) and
  stepR F replaces Yc by F z, keeping X, cR and Tl (stepR_val); both are programs (cf_ptOf, cf_stepR). With F = one
  round (Pnp3065) this is the step of the round loop, and its output again has the round-input shape.
    * ptOf, restOf, seedOf, stepR, ptOf_val, stepR_val, cf_ptOf, cf_restOf, cf_stepR.
  CIC dependence: none.
-/
import found.Pnp3060
namespace Found.Pnp3067
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3060 (cf_sf cf_ff)

/-- the code of the current point. -/
def ptOf (z : List Bool) : List Bool := fET (sET (fET z))
/-- the rest of the context. -/
def restOf (z : List Bool) : List Bool := sET (sET (fET z))
/-- the seed code. -/
def seedOf (z : List Bool) : List Bool := fET (fET z)

/-- replace the current point by F z. -/
def stepR (F : List Bool -> List Bool) (z : List Bool) : List Bool :=
  enc (enc (seedOf z) (enc (F z) (restOf z))) (sET z)

theorem ptOf_val (X Yc cR Tl : List Bool) : ptOf (enc (enc X (enc Yc cR)) Tl) = Yc := by
  show fET (sET (fET (enc (enc X (enc Yc cR)) Tl))) = Yc
  rw [fET_enc, sET_enc, fET_enc]

theorem stepR_val (F : List Bool -> List Bool) (X Yc cR Tl : List Bool) :
    stepR F (enc (enc X (enc Yc cR)) Tl) = enc (enc X (enc (F (enc (enc X (enc Yc cR)) Tl)) cR)) Tl := by
  show enc (enc (fET (fET (enc (enc X (enc Yc cR)) Tl))) (enc (F (enc (enc X (enc Yc cR)) Tl))
    (sET (sET (fET (enc (enc X (enc Yc cR)) Tl)))))) (sET (enc (enc X (enc Yc cR)) Tl)) = _
  rw [fET_enc, fET_enc, sET_enc, sET_enc, sET_enc]

theorem cf_ptOf : CompF (fun _ => True) ptOf :=
  cf_comp _ _ (fun w => sET (fET w)) fET cf_sf cf_fET (fun _ _ => True.intro)

theorem cf_restOf : CompF (fun _ => True) restOf :=
  cf_comp _ _ (fun w => sET (fET w)) sET cf_sf cf_sET (fun _ _ => True.intro)

/-- **the state step is a program.** -/
theorem cf_stepR (R : List Bool -> Prop) (F : List Bool -> List Bool) (cF : CompF R F) : CompF R (stepR F) :=
  cf_cons2 R _ _ (cf_cons2 R _ _ (cf_mono _ R _ cf_ff (fun _ _ => True.intro))
      (cf_cons2 R _ _ cF (cf_mono _ R _ cf_restOf (fun _ _ => True.intro))))
    (cf_mono _ R _ cf_sET (fun _ _ => True.intro))

end Found.Pnp3067

#print axioms Found.Pnp3067.ptOf_val
#print axioms Found.Pnp3067.stepR_val
#print axioms Found.Pnp3067.cf_ptOf
#print axioms Found.Pnp3067.cf_restOf
#print axioms Found.Pnp3067.cf_stepR
