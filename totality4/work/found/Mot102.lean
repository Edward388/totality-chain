/-
  T333 piece Mot102. found/Mot102 -- after the change of coordinates sigma_c, the coefficients of
  sigma_c f as a polynomial in x: beyond the degree bound D they are 0, and at x^D the coefficient
  is the constant Etop (1 :: c) f D (lead_sig). With Mot99 this makes sigma_c f a polynomial in x
  over F[y] whose top coefficient is a nonzero constant.

  The value of the linear substitution at x0 is the value of f at the shifted point (subL_ev, via
  hornerL_ev); the x-coefficient list of sigma_c f evaluated at b and subL f at (0 :: b, 1 :: c)
  have the same values at every x0 (Mot101 ev_sig), hence the same coefficients (Mot74 poly_eq); the
  coefficient polynomials are then determined pointwise (Mot92 poly_eqT).
    * hornerL_ev, subL_ev, coef_sig, lead_sig.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot101

namespace Found.Mot102

open DetChain (add_zero' mul_zero)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef Ext)
open Found.Mot61 (ev_add ev_mul)
open Found.Mot63 (coef_map)
open Found.Mot74 (poly_eq)
open Found.Mot88 (tow evT)
open Found.Mot90 (cT map_comp map_pt)
open Found.Mot92 (poly_eqT)
open Found.Mot94 (hornerL hd0 tl0 subL)
open Found.Mot95 (TdLe Etop sub_top)
open Found.Mot97 (ev_gen)
open Found.Mot100 (padK evT_cT)
open Found.Mot101 (addP sig ev_sig)

section
variable {R : Type} (F : Fld R)

theorem hornerL_ev (x0 : R) (beta : List R) : forall us : List (List R),
    evalU F.toCRing x0 (hornerL F.toCRing beta us) = evalU F.toCRing (evalU F.toCRing x0 beta) (us.map (evalU F.toCRing x0))
  | [] => rfl
  | u :: us => by
    show evalU F.toCRing x0 (Found.Mot58.addR F.toCRing u (Found.Mot58.mulR F.toCRing beta (hornerL F.toCRing beta us))) = _
    rw [ev_add, ev_mul, hornerL_ev x0 beta us]
    rfl

/-- The value of the linear substitution at x0 is the value of f at the shifted point. -/
theorem subL_ev (x0 : R) : forall (k : Nat) (b c : List R) (p : (tow F k).T),
    evalU F.toCRing x0 (subL F k b c p) = (evT F k (addP F x0 (padK F k b) c)).f p
  | 0, _, _, a => (congrArg (F.add a) (mul_zero F.toCRing x0)).trans (add_zero' F.toCRing a)
  | k + 1, b, c, p => by
    refine (hornerL_ev F x0 _ _).trans ?_
    refine Eq.trans ?_ (ev_gen F k (addP F x0 (padK F (k + 1) b) c) p).symm
    have e1 : evalU F.toCRing x0 [hd0 F.toCRing b, hd0 F.toCRing c] = F.add (hd0 F.toCRing b) (F.mul (hd0 F.toCRing c) x0) := by
      show F.add (hd0 F.toCRing b) (F.mul x0 (F.add (hd0 F.toCRing c) (F.mul x0 F.zero))) = _
      rw [mul_zero, add_zero', F.mul_comm]
    rw [e1, map_comp]
    exact congrArg (evalU F.toCRing _) (map_pt _ _ (fun q => subL_ev x0 k (tl0 b) (tl0 c) q) p.1)

/-- The x-coefficients of sigma_c f at b are those of f(b + c x, x). -/
theorem coef_sig (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (c b : List R) (f : (tow F (k + 1)).T) :
    Ext F.toCRing (((sig F k c).f f).1.map (evT F k b).f) (subL F (k + 1) (F.zero :: b) (F.one :: c) f) :=
  poly_eq F closed _ _ (fun x0 => by
    refine ((ev_gen F k (x0 :: b) ((sig F k c).f f)).symm.trans (ev_sig F k c x0 b f)).trans ?_
    refine Eq.trans ?_ (subL_ev F x0 (k + 1) (F.zero :: b) (F.one :: c) f).symm
    have e : F.add F.zero (F.mul F.one x0) = x0 := by rw [F.one_mul, F.zero_add]
    show (evT F (k + 1) (x0 :: addP F x0 (padK F k b) c)).f f =
      (evT F (k + 1) (F.add F.zero (F.mul F.one x0) :: addP F x0 (padK F k b) c)).f f
    rw [e])

/-- The top x-coefficient of sigma_c f is the constant Etop (1 :: c) f D; beyond D they vanish. -/
theorem lead_sig (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (c : List R) (f : (tow F (k + 1)).T) (D : Nat) (hd : TdLe F (k + 1) f D) :
    (forall j, D < j -> coef (tow F k).K ((sig F k c).f f).1 j = (tow F k).K.zero) /\
      coef (tow F k).K ((sig F k c).f f).1 D = (cT F k).f (Etop F (k + 1) (F.one :: c) f D) := by
  have val : forall j b, (evT F k b).f (coef (tow F k).K ((sig F k c).f f).1 j) =
      coef F.toCRing (subL F (k + 1) (F.zero :: b) (F.one :: c) f) j := fun j b =>
    (coef_map (tow F k).K F.toCRing (evT F k b) _ j).symm.trans (coef_sig F closed k c b f j)
  refine ⟨fun j hj => poly_eqT F closed k _ _ (fun b => ?_), poly_eqT F closed k _ _ (fun b => ?_)⟩
  · rw [val, (evT F k b).zero]
    exact (sub_top F (k + 1) (F.zero :: b) (F.one :: c) f D hd).1 j hj
  · rw [val, evT_cT]
    exact (sub_top F (k + 1) (F.zero :: b) (F.one :: c) f D hd).2

end

end Found.Mot102

#print axioms Found.Mot102.hornerL_ev
#print axioms Found.Mot102.subL_ev
#print axioms Found.Mot102.coef_sig
#print axioms Found.Mot102.lead_sig
