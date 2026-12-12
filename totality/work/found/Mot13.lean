/-
  T333 piece Mot13. found/Mot13 -- negation and products of polynomials at the level of
  coefficients; equality in the local ring is reflexive and symmetric (definition ladder toward
  intersection numbers, the standard conjectures and motives).

  Coefficients of a negated polynomial are negated (coeff_negP); a product with a negated factor
  on either side has negated coefficients (coeff_mulP_negR, coeff_mulP_negL); a product
  distributes over a sum on the right (coeff_mulP_appR); multiplying by the constant 1 keeps the
  coefficients (coeff_one_mul). Hence an ideal is closed under negation (inId_neg) and respects
  equality of polynomials (inId_peq), and LocEq is reflexive and symmetric (locEq_refl,
  locEq_symm). Transitivity needs the product to be associative and commutative up to PEq (Mot14).
    * onePol;
    * sel_neg, coeff_negP, coeff_mulT_neg, coeff_mulT_negT, coeff_mulP_negR, coeff_mulP_negL,
      mulT_app, coeff_mulP_appR, coeff_one_mul, inId_peq, inId_neg, eval_one, locEq_refl, locEq_symm.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot12

namespace Found.Mot13

open DetChain (CRing)
open Found.Mot1 (Fld Mon Pol coeff PEq addP mulT mulP coeff_add)
open Found.Mot2 (InId)
open Found.Mot8 (AffVar)
open Found.Mot9 (evalP)
open Found.Mot10 (negP neg_add' Frac)
open Found.Mot12 (LocEq)

section
variable {R : Type} (K : CRing R)

theorem neg_zero' : K.neg K.zero = K.zero :=
  (DetChain.neg_unique K K.zero K.zero (K.zero_add K.zero)).symm

theorem sel_neg (b : Bool) (c : R) :
    Found.Mot1.coeff.selC b (K.neg c) K.zero = K.neg (Found.Mot1.coeff.selC b c K.zero) := by
  cases b with
  | true => rfl
  | false => exact (neg_zero' K).symm

theorem coeff_negP (e : Mon) : forall p : Pol R, coeff K e (negP K p) = K.neg (coeff K e p)
  | [] => (neg_zero' K).symm
  | t :: p => by
    show K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL t.2 e) (K.neg t.1) K.zero) (coeff K e (negP K p)) =
      K.neg (K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL t.2 e) t.1 K.zero) (coeff K e p))
    rw [sel_neg, coeff_negP e p, neg_add']

theorem mul_neg_r (a c : R) : K.mul a (K.neg c) = K.neg (K.mul a c) := by
  rw [K.mul_comm, DetChain.neg_mul_left, K.mul_comm]

/-- t times a negated polynomial. -/
theorem coeff_mulT_neg (e : Mon) (t : R × Mon) : forall u : Pol R,
    coeff K e (mulT K t (negP K u)) = K.neg (coeff K e (mulT K t u))
  | [] => (neg_zero' K).symm
  | s :: u => by
    show K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL (Found.Mot1.addV t.2 s.2) e) (K.mul t.1 (K.neg s.1)) K.zero)
        (coeff K e (mulT K t (negP K u))) =
      K.neg (K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL (Found.Mot1.addV t.2 s.2) e) (K.mul t.1 s.1) K.zero)
        (coeff K e (mulT K t u)))
    rw [mul_neg_r, sel_neg, coeff_mulT_neg e t u, neg_add']

/-- A negated term times a polynomial. -/
theorem coeff_mulT_negT (e : Mon) (t : R × Mon) : forall u : Pol R,
    coeff K e (mulT K (K.neg t.1, t.2) u) = K.neg (coeff K e (mulT K t u))
  | [] => (neg_zero' K).symm
  | s :: u => by
    show K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL (Found.Mot1.addV t.2 s.2) e) (K.mul (K.neg t.1) s.1) K.zero)
        (coeff K e (mulT K (K.neg t.1, t.2) u)) =
      K.neg (K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL (Found.Mot1.addV t.2 s.2) e) (K.mul t.1 s.1) K.zero)
        (coeff K e (mulT K t u)))
    rw [DetChain.neg_mul_left, sel_neg, coeff_mulT_negT e t u, neg_add']

theorem coeff_mulP_negR (e : Mon) (u : Pol R) : forall s : Pol R,
    coeff K e (mulP K s (negP K u)) = K.neg (coeff K e (mulP K s u))
  | [] => (neg_zero' K).symm
  | t :: s => by
    show coeff K e (addP (mulT K t (negP K u)) (mulP K s (negP K u))) =
      K.neg (coeff K e (addP (mulT K t u) (mulP K s u)))
    rw [coeff_add, coeff_add, coeff_mulT_neg, coeff_mulP_negR e u s, neg_add']

theorem coeff_mulP_negL (e : Mon) (u : Pol R) : forall s : Pol R,
    coeff K e (mulP K (negP K s) u) = K.neg (coeff K e (mulP K s u))
  | [] => (neg_zero' K).symm
  | t :: s => by
    show coeff K e (addP (mulT K (K.neg t.1, t.2) u) (mulP K (negP K s) u)) =
      K.neg (coeff K e (addP (mulT K t u) (mulP K s u)))
    rw [coeff_add, coeff_add, coeff_mulT_negT, coeff_mulP_negL e u s, neg_add']

theorem mulT_app (t : R × Mon) : forall u v : Pol R, mulT K t (u ++ v) = mulT K t u ++ mulT K t v
  | [], _ => rfl
  | _ :: u, v => congrArg (List.cons _) (mulT_app t u v)

theorem coeff_mulP_appR (e : Mon) (u v : Pol R) : forall s : Pol R,
    coeff K e (mulP K s (addP u v)) = K.add (coeff K e (mulP K s u)) (coeff K e (mulP K s v))
  | [] => (K.zero_add K.zero).symm
  | t :: s => by
    show coeff K e (addP (mulT K t (u ++ v)) (mulP K s (addP u v))) =
      K.add (coeff K e (addP (mulT K t u) (mulP K s u))) (coeff K e (addP (mulT K t v) (mulP K s v)))
    rw [mulT_app]
    show coeff K e (addP (addP (mulT K t u) (mulT K t v)) (mulP K s (addP u v))) = _
    rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_mulP_appR e u v s, DetChain.add_mid4 K]

def onePol : Pol R := [(K.one, [])]

theorem coeff_mulT_one (e : Mon) : forall u : Pol R, coeff K e (mulT K (K.one, []) u) = coeff K e u
  | [] => rfl
  | s :: u => by
    show K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL s.2 e) (K.mul K.one s.1) K.zero) (coeff K e (mulT K (K.one, []) u)) =
      K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL s.2 e) s.1 K.zero) (coeff K e u)
    rw [K.one_mul, coeff_mulT_one e u]

theorem coeff_one_mul (e : Mon) (u : Pol R) : coeff K e (mulP K (onePol K) u) = coeff K e u := by
  show coeff K e (addP (mulT K (K.one, []) u) []) = _
  rw [coeff_add, coeff_mulT_one]
  exact DetChain.add_zero' K _

theorem inId_peq (gs : List (Pol R)) (f g : Pol R) (h : PEq K f g) (hg : InId K gs g) : InId K gs f := by
  have ⟨cs, e⟩ := hg
  exact Exists.intro cs (Found.Mot1.peq_trans K _ _ _ h e)

theorem comb_neg (e : Mon) : forall (cs gs : List (Pol R)),
    coeff K e (InId.comb K (cs.map (negP K)) gs) = K.neg (coeff K e (InId.comb K cs gs))
  | [], _ => (neg_zero' K).symm
  | _ :: _, [] => (neg_zero' K).symm
  | c :: cs, g :: gs => by
    show coeff K e (addP (mulP K (negP K c) g) (InId.comb K (cs.map (negP K)) gs)) =
      K.neg (coeff K e (addP (mulP K c g) (InId.comb K cs gs)))
    rw [coeff_add, coeff_add, coeff_mulP_negL, comb_neg e cs gs, neg_add']

theorem inId_neg (gs : List (Pol R)) (f : Pol R) (hf : InId K gs f) : InId K gs (negP K f) := by
  have ⟨cs, e⟩ := hf
  exact Exists.intro (cs.map (negP K)) (fun m => by rw [coeff_negP, e m, comb_neg])

theorem eval_one (pt : List R) : evalP K (onePol K) pt = K.one := by
  show K.add (K.mul K.one (Found.Mot9.evalM K [] pt)) K.zero = K.one
  rw [DetChain.add_zero' K, K.one_mul]
  rfl

end

section
variable {R : Type} (F : Fld R)

theorem locEq_refl (V : AffVar (R := R)) (pt : List R) (a : Frac F pt) : LocEq F V pt a a := by
  refine Exists.intro (onePol F.toCRing) (And.intro ?_ ?_)
  · rw [eval_one]; exact F.one_ne_zero
  · refine Exists.intro [] (fun e => ?_)
    show coeff F.toCRing e (mulP F.toCRing (onePol F.toCRing)
      (addP (mulP F.toCRing a.num a.den) (negP F.toCRing (mulP F.toCRing a.num a.den)))) = F.zero
    rw [coeff_one_mul, coeff_add, coeff_negP]
    exact F.add_neg _

theorem locEq_symm (V : AffVar (R := R)) (pt : List R) (a b : Frac F pt) (h : LocEq F V pt a b) : LocEq F V pt b a := by
  have ⟨s, hs, hI⟩ := h
  refine Exists.intro s (And.intro hs ?_)
  apply inId_peq F.toCRing _ _ _ _ (inId_neg F.toCRing _ _ hI)
  intro e
  rw [coeff_mulP_appR, coeff_negP, coeff_mulP_appR, coeff_mulP_negR, coeff_mulP_negR, <- neg_add',
    DetChain.neg_neg' F.toCRing, F.add_comm]

end

end Found.Mot13

#print axioms Found.Mot13.neg_zero'
#print axioms Found.Mot13.sel_neg
#print axioms Found.Mot13.coeff_negP
#print axioms Found.Mot13.mul_neg_r
#print axioms Found.Mot13.coeff_mulT_neg
#print axioms Found.Mot13.coeff_mulT_negT
#print axioms Found.Mot13.coeff_mulP_negR
#print axioms Found.Mot13.coeff_mulP_negL
#print axioms Found.Mot13.mulT_app
#print axioms Found.Mot13.coeff_mulP_appR
#print axioms Found.Mot13.coeff_mulT_one
#print axioms Found.Mot13.coeff_one_mul
#print axioms Found.Mot13.inId_peq
#print axioms Found.Mot13.comb_neg
#print axioms Found.Mot13.inId_neg
#print axioms Found.Mot13.eval_one
#print axioms Found.Mot13.locEq_refl
#print axioms Found.Mot13.locEq_symm
