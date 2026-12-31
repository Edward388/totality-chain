/-
  T330 piece 3603. found/Pnp3603 -- H67 route (i), step 8f-7i (path P6): a bounded existential stays a test.
  Pnp3256 gives the bounded for-all check allW as a test under NP_RM in P_RM (kept as a theorem hypothesis). Here the
  bounded existential exS P b x (some w with |w| <= pe b |x| passes P) is written as exW of the negated test, is in
  NP_RM, and so is a test under NPinP (bf_exS); its value is the existential (exS_iff). With allW this gives the three
  alternating bounded quantifiers of the Lautemann form of the approximate count.
    * exS, exS_iff, bf_exS.
  CIC dependence: none.
-/
import found.Pnp3256
namespace Found.Pnp3603
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp3 (PE pe)
open Found.Pnp267 (T)
open Found.Pnp1010 (BF)
open Found.Pnp3256 (exW exW_iff)

/-- some short w passes P. -/
def exS (P : List Bool -> Bool) (b : PE) (x : List Bool) : Bool := exW (fun z => !(P z)) b x

theorem exS_iff (P : List Bool -> Bool) (b : PE) (x : List Bool) :
    exS P b x = true <-> Exists fun w : List Bool => w.length <= pe b x.length /\ P (enc x w) = true := by
  constructor
  · intro h
    match (exW_iff (fun z => !(P z)) b x).1 h with
    | ⟨w, hl, hw⟩ =>
      refine ⟨w, hl, ?_⟩
      cases e : P (enc x w) with
      | true => rfl
      | false => rw [e] at hw; exact Bool.noConfusion hw
  · intro ⟨w, hl, hw⟩
    refine (exW_iff (fun z => !(P z)) b x).2 ⟨w, hl, ?_⟩
    show (!(!(P (enc x w)))) = true
    rw [hw]; rfl

/-- **under NPinP the bounded existential is a test.** -/
theorem bf_exS (hp : Found.Pnp3035.NPinP) (P : List Bool -> Bool) (b : PE) (hP : BF T P) : BF T (exS P b) :=
  match hp _ (Found.Pnp3256.np_exW (fun z => !(P z)) b (Found.Pnp1010.bf_not T P hP)) with
  | ⟨D, e, hD⟩ => Found.Pnp1062.bf_dec _ D e hD (fun z => z) (Found.Owf219.cf_id T)

end Found.Pnp3603

#print axioms Found.Pnp3603.exS_iff
#print axioms Found.Pnp3603.bf_exS
