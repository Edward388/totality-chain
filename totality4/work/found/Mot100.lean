/-
  T333 piece Mot100. found/Mot100 -- evaluation facts in the tower: constants evaluate to
  themselves (evT_cT), the variable x of level k + 1 evaluates to the first coordinate (evT_X),
  lifted elements ignore it (evT_cH), the variables evaluate to the (padded) coordinates (evT_vars),
  and substitution into level 0 is evaluation (evG0).
    * padK; ev_const, evT_cT, evT_X, evT_cH, evT_vars, evG0, evT_comp.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot99

namespace Found.Mot100

open DetChain (add_zero' mul_zero)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot55 (RHom)
open Found.Mot61 (ev_trim)
open Found.Mot62 (cH X)
open Found.Mot63 (rcomp)
open Found.Mot88 (fZ tow evT)
open Found.Mot90 (evG cT evG_succ evG_nil evG_nat map_comp map_pt)
open Found.Mot91 (vars)
open Found.Mot94 (hd0 tl0)
open Found.Mot97 (ev_gen)

section
variable {R : Type} (F : Fld R)

/-- The first k coordinates, missing ones 0. -/
def padK : Nat -> List R -> List R
  | 0, _ => []
  | k + 1, b => hd0 F.toCRing b :: padK k (tl0 b)

theorem ev_const (k : Nat) (pt : List R) (v : (tow F k).T) :
    (evT F (k + 1) pt).f ((cH (tow F k).K (tow F k).Z).f v) = (evT F k (tl0 pt)).f v := by
  refine (ev_gen F k pt ((cH (tow F k).K (tow F k).Z).f v)).trans ?_
  refine (Found.Mot69.ev_ext F.toCRing _ _ ([v].map (evT F k (tl0 pt)).f) (Found.Mot63.map_congr (tow F k).K F.toCRing
    (evT F k (tl0 pt)) _ _ (Found.Mot60.ext_mk (tow F k).K (tow F k).Z [v]))).trans ?_
  show F.add ((evT F k (tl0 pt)).f v) (F.mul _ F.zero) = _
  rw [mul_zero, add_zero']

theorem evT_cT : forall (k : Nat) (pt : List R) (a : R), (evT F k pt).f ((cT F k).f a) = a
  | 0, _, _ => rfl
  | k + 1, pt, a => (ev_const F k pt ((cT F k).f a)).trans (evT_cT k (tl0 pt) a)

theorem evT_cH (k : Nat) (pt : List R) (v : (tow F k).T) :
    (evT F (k + 1) pt).f ((cH (tow F k).K (tow F k).Z).f v) = (evT F k (tl0 pt)).f v := ev_const F k pt v

theorem evT_X (k : Nat) (pt : List R) : (evT F (k + 1) pt).f (X (tow F k).K (tow F k).Z) = hd0 F.toCRing pt := by
  refine (ev_gen F k pt (X (tow F k).K (tow F k).Z)).trans ?_
  refine (Found.Mot69.ev_ext F.toCRing _ _ ([(tow F k).K.zero, (tow F k).K.one].map (evT F k (tl0 pt)).f)
    (Found.Mot63.map_congr (tow F k).K F.toCRing (evT F k (tl0 pt)) _ _
      (Found.Mot60.ext_mk (tow F k).K (tow F k).Z [(tow F k).K.zero, (tow F k).K.one]))).trans ?_
  show F.add ((evT F k (tl0 pt)).f (tow F k).K.zero)
    (F.mul (hd0 F.toCRing pt) (F.add ((evT F k (tl0 pt)).f (tow F k).K.one) (F.mul (hd0 F.toCRing pt) F.zero))) = _
  rw [(evT F k (tl0 pt)).zero, (evT F k (tl0 pt)).one, mul_zero, add_zero', F.mul_comm, F.one_mul, F.zero_add]

/-- The variables evaluate to the coordinates. -/
theorem evT_vars : forall (k : Nat) (pt : List R), (vars F k).map (evT F k pt).f = padK F k pt
  | 0, _ => rfl
  | k + 1, pt => by
    have h1 : ((vars F k).map (cH (tow F k).K (tow F k).Z).f).map (evT F (k + 1) pt).f = padK F k (tl0 pt) :=
      (map_comp _ _ _).trans ((map_pt _ _ (fun v => evT_cH F k pt v) _).trans (evT_vars k (tl0 pt)))
    exact congr (congrArg List.cons (evT_X F k pt)) h1

/-- Substitution into level 0 with constants fixed is evaluation. -/
theorem evG0 (c : RHom F.toCRing (tow F 0).K) (hc : forall a, c.f a = a) :
    forall (k : Nat) (pt : List R) (p : (tow F k).T), (evG F k (tow F 0) c pt).f p = (evT F k pt).f p
  | 0, _, p => hc p
  | k + 1, [], p =>
    (evG_nil F k (tow F 0) c p).trans ((congrArg (evalU F.toCRing F.zero)
      (map_pt _ _ (fun q => evG0 c hc k [] q) p.1)).trans (ev_gen F k [] p).symm)
  | k + 1, b :: pt, p =>
    (evG_succ F k (tow F 0) c b pt p).trans ((congrArg (evalU F.toCRing b)
      (map_pt _ _ (fun q => evG0 c hc k pt q) p.1)).trans (ev_gen F k (b :: pt) p).symm)

/-- Evaluating a substitution: substitute the evaluated entries. -/
theorem evT_comp (k j : Nat) (pt : List R) (pts : List (tow F j).T) (p : (tow F k).T) :
    (evT F j pt).f ((evG F k (tow F j) (cT F j) pts).f p) = (evT F k (pts.map (evT F j pt).f)).f p :=
  (evG_nat F (tow F j) (tow F 0) (evT F j pt) k (cT F j) pts p).trans
    (evG0 F _ (fun a => evT_cT F j pt a) k _ p)

end

end Found.Mot100

#print axioms Found.Mot100.ev_const
#print axioms Found.Mot100.evT_cT
#print axioms Found.Mot100.evT_cH
#print axioms Found.Mot100.evT_X
#print axioms Found.Mot100.evT_vars
#print axioms Found.Mot100.evG0
#print axioms Found.Mot100.evT_comp
