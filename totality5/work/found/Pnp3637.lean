/-
  T330 piece 3637. found/Pnp3637 -- H67 route (i), UConv step u2b: the counter step as a computed function.
  incE v = zeros (lead v) ++ true :: drop (lead v + 1) v equals the binary increment incB v of Pnp3636 (incE_eq),
  and is computed on every string (cf_incE) from the leading-ones count, the zero list and the unary drop. The scan
  step stepC (b :: v) = incB v drops the scanned bit and increments (stepC_val, cf_stepC), so by rm_of_cf it is one
  register program; it is the step function the length scan of the UConv wrapper calls on each input bit.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3636
import found.Pnp625
import found.Pnp2946
import found.Pnp271

namespace Found.Pnp3637
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Owf37 (dp)
open Found.Owf308 (lead)
open Found.Owf219 (CompF cf_comp cf_ext cf_id)
open Found.Pnp3636 (incB)

def incE (v : List Bool) : List Bool := Found.Pnp625.zsF (tr (lead v)) ++ (true :: dp (lead v + 1) v)

theorem dp0 : forall v : List Bool, dp 0 v = v
  | [] => rfl
  | _ :: _ => rfl

theorem inc_form : forall v : List Bool, Found.Pnp625.zs (lead v) ++ (true :: dp (lead v + 1) v) = incB v
  | [] => rfl
  | false :: r => by
    show true :: dp 0 r = true :: r
    rw [dp0 r]
  | true :: r => by
    show false :: (Found.Pnp625.zs (lead r) ++ (true :: dp (lead r + 1) r)) = false :: incB r
    rw [inc_form r]

theorem incE_eq (v : List Bool) : incE v = incB v := by
  show Found.Pnp625.zsF (tr (lead v)) ++ (true :: dp (lead v + 1) v) = incB v
  rw [Found.Pnp625.zsF_val, Found.Pnp23.tr_len]
  exact inc_form v

theorem cf_incE (P : List Bool -> Prop) : CompF P incE := by
  have cL : CompF P (fun z => tr (lead z)) := Found.Pnp2445.cf_leadOf (fun z => z) (cf_id P)
  have cZ : CompF P (fun z => Found.Pnp625.zsF (tr (lead z))) :=
    cf_comp P (fun _ => True) _ Found.Pnp625.zsF cL Found.Pnp625.cf_zsF (fun _ _ => True.intro)
  have cK : CompF P (fun z => true :: tr (lead z)) := Found.Pnp2946.cf_cons1 _ cL
  have cD : CompF P (fun z => dp (lead z + 1) z) :=
    Found.Owf275.cf_dp2 P (fun z => true :: tr (lead z)) (fun z => z) cK (cf_id P) (fun z => lead z + 1) (fun _ _ => rfl)
  have cT : CompF P (fun z => true :: dp (lead z + 1) z) := Found.Pnp2946.cf_cons1 _ cD
  exact Found.Owf274.cf_app2 P _ _ cZ cT

/-- the scan step: drop the scanned bit, increment the counter. -/
def stepC (z : List Bool) : List Bool := incE (dp 1 z)

theorem stepC_val (b : Bool) (v : List Bool) : stepC (b :: v) = incB v := by
  show incE (dp 0 v) = incB v
  rw [dp0 v, incE_eq]

theorem cf_stepC (P : List Bool -> Prop) : CompF P stepC := by
  have c1 : CompF P (fun z => dp 1 z) :=
    Found.Owf275.cf_dp2 P (fun _ => tr 1) (fun z => z) (Found.Pnp271.cf_const P (tr 1)) (cf_id P) (fun _ => 1) (fun _ _ => rfl)
  exact cf_comp P (fun _ => True) _ incE c1 (cf_incE _) (fun _ _ => True.intro)

end Found.Pnp3637

#print axioms Found.Pnp3637.dp0
#print axioms Found.Pnp3637.inc_form
#print axioms Found.Pnp3637.incE_eq
#print axioms Found.Pnp3637.cf_incE
#print axioms Found.Pnp3637.stepC_val
#print axioms Found.Pnp3637.cf_stepC
