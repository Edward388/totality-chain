/-
  T333 piece Mot29. found/Mot29 -- two coordinate axes in the plane meet at the origin with
  multiplicity 1 (definition ladder toward intersection numbers, the standard conjectures and
  motives).

  Normalising exponents does not change values (evalM_nrm, evalP_normP), so polynomials equal up
  to trailing zeros have equal values (peqN_eval). For Z = {x_0 = 0} and W = {x_1 = 0}, the ideal
  I_Z + I_W is the ideal of both variables (gens_two). The constant 1 is a basis of the quotient:
  every p is p(0) modulo the ideal (Mot24.split_origin), and a constant c in the ideal vanishes at
  the origin, so c = 0. Hence IMult Z W = 1 (axes_mult).
    * evalM_nrm, evalP_normP, peqN_eval, normP_neg, peqN_neg, gens_two, one_basis, axes_mult.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot28

namespace Found.Mot29

open DetChain (CRing)
open Found.Mot1 (Fld Mon Pol PEq addP mulP coeff coeff_add)
open Found.Mot2 (InId)
open Found.Mot9 (powR evalM evalP evalP_add)
open Found.Mot10 (negP)
open Found.Mot11 (peq_eval)
open Found.Mot12 (inId_eval)
open Found.Mot13 (onePol coeff_negP)
open Found.Mot17 (hd0 tl evalM_ht mul_one')
open Found.Mot19 (cz nrm normP PEqN cz_cases peqN_trans peqN_of_peq peqN_add peqN_refl normP_app)
open Found.Mot23 (G vars_zero)
open Found.Mot24 (split_origin)
open Found.Mot27 (lcF lcL cst AllL)
open Found.Mot28 (IdealP BasisP LenP InIdN idealN IMult)

section
variable {R : Type} (K : CRing R)

theorem evalM_nrm : forall (m : Mon) (pt : List R), evalM K (nrm m) pt = evalM K m pt
  | [], _ => rfl
  | a :: v, pt => by
    show evalM K (cz a (nrm v)) pt = evalM K (a :: v) pt
    rw [evalM_ht]
    cases cz_cases a (nrm v) with
    | inl h =>
      have ⟨ha, hv, hc⟩ := h
      rw [hc, ha, <- evalM_nrm v (tl pt), hv]
      show K.one = K.mul K.one K.one
      rw [K.one_mul]
    | inr h =>
      rw [h, evalM_ht, evalM_nrm v (tl pt)]

theorem evalP_normP (pt : List R) : forall f : Pol R, evalP K (normP f) pt = evalP K f pt
  | [] => rfl
  | t :: f => by
    show K.add (K.mul t.1 (evalM K (nrm t.2) pt)) (evalP K (normP f) pt) = K.add (K.mul t.1 (evalM K t.2 pt)) (evalP K f pt)
    rw [evalM_nrm, evalP_normP pt f]

theorem peqN_eval (pt : List R) (f g : Pol R) (h : PEqN K f g) : evalP K f pt = evalP K g pt := by
  rw [<- evalP_normP K pt f, <- evalP_normP K pt g]
  exact peq_eval K pt _ _ h

theorem normP_neg : forall f : Pol R, normP (negP K f) = negP K (normP f)
  | [] => rfl
  | _ :: f => congrArg (List.cons _) (normP_neg f)

theorem peqN_neg (f g : Pol R) (h : PEqN K f g) : PEqN K (negP K f) (negP K g) := fun e => by
  show coeff K e (normP (negP K f)) = coeff K e (normP (negP K g))
  rw [normP_neg, normP_neg, coeff_negP, coeff_negP, h e]

end

section
variable {R : Type} (F : Fld R)

theorem gens_two : [[(F.one, [1])]] ++ [[(F.one, [0, 1])]] = G F.toCRing 2 := rfl

/-- The constant 1 is a basis of the quotient by the ideal of x_0 and x_1. -/
theorem one_basis : BasisP F (idealN F (G F.toCRing 2)) 2 [onePol F.toCRing] := by
  refine And.intro (And.intro rfl True.intro) (And.intro ?_ ?_)
  · intro p hp
    have ⟨q, hq, e⟩ := split_origin F.toCRing 2 p hp
    refine Exists.intro (fun _ => evalP F.toCRing p []) (Exists.intro q (And.intro hq ?_))
    have hc : PEq F.toCRing (lcF F (fun _ => evalP F.toCRing p []) [onePol F.toCRing]) [(evalP F.toCRing p [], [])] := fun m => by
      show coeff F.toCRing m (addP (mulP F.toCRing [(evalP F.toCRing p [], [])] [(F.one, [])]) []) = _
      rw [coeff_add, Found.Mot18.coeff_scal]
      show F.add (F.mul (evalP F.toCRing p []) (F.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL [] m) F.one F.zero) F.zero)) F.zero =
        F.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL [] m) (evalP F.toCRing p []) F.zero) F.zero
      rw [DetChain.add_zero' F.toCRing (F.mul _ _), DetChain.add_zero' F.toCRing (Found.Mot1.coeff.selC _ F.one F.zero),
        Found.Mot18.sel_scal F.toCRing _ (evalP F.toCRing p []), DetChain.add_zero' F.toCRing]
    have h1 := peqN_add F.toCRing _ _ _ _ e (peqN_neg F.toCRing _ _ (peqN_of_peq F.toCRing _ _ hc))
    refine peqN_trans F.toCRing _ _ _ h1 (fun m => ?_)
    show coeff F.toCRing m (normP ((q ++ [(evalP F.toCRing p [], [])]) ++ negP F.toCRing [(evalP F.toCRing p [], [])])) =
      coeff F.toCRing m (normP q)
    rw [normP_app, normP_app]
    show coeff F.toCRing m (addP (addP (normP q) [(evalP F.toCRing p [], [])]) [(F.neg (evalP F.toCRing p []), [])]) = _
    rw [coeff_add, coeff_add, F.add_assoc]
    show F.add _ (F.add (F.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL [] m) (evalP F.toCRing p []) F.zero) F.zero)
      (F.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL [] m) (F.neg (evalP F.toCRing p [])) F.zero) F.zero)) = _
    cases Found.Mot1.natEqL [] m with
    | true =>
      show F.add _ (F.add (F.add (evalP F.toCRing p []) F.zero) (F.add (F.neg (evalP F.toCRing p [])) F.zero)) = _
      rw [DetChain.add_zero' F.toCRing, DetChain.add_zero' F.toCRing, F.add_neg, DetChain.add_zero' F.toCRing]
    | false =>
      show F.add _ (F.add (F.add F.zero F.zero) (F.add F.zero F.zero)) = _
      rw [F.zero_add, F.zero_add, DetChain.add_zero' F.toCRing]
  · intro cs hl hI hnz
    cases cs with
    | nil => exact hnz
    | cons c cs =>
      cases cs with
      | cons _ _ => exact Nat.noConfusion (Nat.succ.inj hl)
      | nil =>
        have ⟨g, hg, e⟩ := hI
        have v1 := peqN_eval F.toCRing [] _ _ e
        rw [inId_eval F.toCRing [] (G F.toCRing 2) g hg (vars_zero F.toCRing 2)] at v1
        have v2 : evalP F.toCRing (lcL F [c] [onePol F.toCRing]) [] = c := by
          show evalP F.toCRing (addP (mulP F.toCRing [(c, [])] [(F.one, [])]) []) [] = c
          rw [evalP_add, Found.Mot10.evalP_mulP]
          show F.add (F.mul (F.add (F.mul c F.one) F.zero) (F.add (F.mul F.one F.one) F.zero)) F.zero = c
          rw [DetChain.add_zero' F.toCRing, DetChain.add_zero' F.toCRing, DetChain.add_zero' F.toCRing, F.one_mul,
            mul_one' F.toCRing, mul_one' F.toCRing]
        rw [v2] at v1
        cases hnz with
        | inl h => exact h v1
        | inr h => exact h

/-- The coordinate axes of the plane meet at the origin with multiplicity 1. -/
theorem axes_mult : IMult F [[(F.one, [1])]] [[(F.one, [0, 1])]] 2 1 := by
  show LenP F (idealN F ([[(F.one, [1])]] ++ [[(F.one, [0, 1])]])) 2 1
  rw [gens_two]
  exact Exists.intro [onePol F.toCRing] (And.intro (one_basis F) rfl)

end

end Found.Mot29

#print axioms Found.Mot29.evalM_nrm
#print axioms Found.Mot29.evalP_normP
#print axioms Found.Mot29.peqN_eval
#print axioms Found.Mot29.normP_neg
#print axioms Found.Mot29.peqN_neg
#print axioms Found.Mot29.gens_two
#print axioms Found.Mot29.one_basis
#print axioms Found.Mot29.axes_mult
