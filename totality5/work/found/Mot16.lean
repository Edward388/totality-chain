/-
  T333 piece Mot16. found/Mot16 -- the operations of the local ring respect its equality
  (definition ladder toward intersection numbers, the standard conjectures and motives).

  For fractions at pt, sum, product and negation respect LocEq. Left congruence: with the same
  witness s, the difference for a + c and b + c has the same coefficients as
  (c' c') s (a b' - b a') (add_identity), and for a c and b c as (c c') s (a b' - b a')
  (mul_identity); negation multiplies the difference by -1 (neg_identity). Sum and product are
  commutative up to LocEq (witness 1; the difference has zero coefficients), which gives the right
  congruences. So addF, mulF and negF are well defined on the local ring.
    * r4, inId_zero, add_identity, mul_identity, neg_identity, zero_identity, locEq_add_l,
      locEq_mul_l, locEq_neg, locEq_add_comm, locEq_mul_comm, locEq_add_r, locEq_mul_r,
      locEq_add, locEq_mul.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot15

namespace Found.Mot16

open DetChain (CRing)
open Found.Mot1 (Fld Mon Pol coeff PEq addP mulP coeff_add peq_trans peq_symm)
open Found.Mot2 (InId)
open Found.Mot8 (AffVar)
open Found.Mot10 (negP Frac addF mulF negF)
open Found.Mot12 (LocEq)
open Found.Mot13 (coeff_negP coeff_mulP_appR coeff_mulP_negR coeff_mulP_negL inId_peq inId_neg onePol
  coeff_one_mul eval_one)
open Found.Mot14 (mul_congr_l mul_congr_r)
open Found.Mot15 (pc pa pl split_coeff mulP_app_l inId_mul locEq_trans)

section
variable {R : Type} (K : CRing R)

theorem r4 (x u y v : Pol R) : PEq K (mulP K (mulP K x u) (mulP K y v)) (mulP K (mulP K u v) (mulP K x y)) :=
  peq_trans K _ _ _ (pa K x u (mulP K y v))
    (peq_trans K _ _ _ (mul_congr_r K x _ _ (pl K u y v))
      (peq_trans K _ _ _ (peq_symm K _ _ (pa K x y (mulP K u v))) (pc K (mulP K x y) (mulP K u v))))

theorem inId_zero (gs : List (Pol R)) : InId K gs [] := Exists.intro [] (fun _ => rfl)

theorem sum_cancel (r1 r3 c : R) :
    K.add (K.add r1 c) (K.neg (K.add r3 c)) = K.add r1 (K.neg r3) := by
  rw [<- Found.Mot10.neg_add' K, DetChain.add_mid4 K, K.add_neg, DetChain.add_zero' K]

theorem add_identity (s an ad bn bd cn cd : Pol R) :
    PEq K (mulP K s (addP (mulP K (addP (mulP K an cd) (mulP K cn ad)) (mulP K bd cd))
        (negP K (mulP K (addP (mulP K bn cd) (mulP K cn bd)) (mulP K ad cd)))))
      (mulP K (mulP K cd cd) (mulP K s (addP (mulP K an bd) (negP K (mulP K bn ad))))) := by
  intro e
  have q1 : mulP K (addP (mulP K an cd) (mulP K cn ad)) (mulP K bd cd) =
      addP (mulP K (mulP K an cd) (mulP K bd cd)) (mulP K (mulP K cn ad) (mulP K bd cd)) := mulP_app_l K _ _ _
  have q2 : mulP K (addP (mulP K bn cd) (mulP K cn bd)) (mulP K ad cd) =
      addP (mulP K (mulP K bn cd) (mulP K ad cd)) (mulP K (mulP K cn bd) (mulP K ad cd)) := mulP_app_l K _ _ _
  have i1 : coeff K e (mulP K s (mulP K (mulP K an cd) (mulP K bd cd))) =
      coeff K e (mulP K (mulP K cd cd) (mulP K s (mulP K an bd))) :=
    peq_trans K _ _ _ (mul_congr_r K s _ _ (r4 K an cd bd cd)) (pl K s (mulP K cd cd) (mulP K an bd)) e
  have i3 : coeff K e (mulP K s (mulP K (mulP K bn cd) (mulP K ad cd))) =
      coeff K e (mulP K (mulP K cd cd) (mulP K s (mulP K bn ad))) :=
    peq_trans K _ _ _ (mul_congr_r K s _ _ (r4 K bn cd ad cd)) (pl K s (mulP K cd cd) (mulP K bn ad)) e
  have i2 : coeff K e (mulP K s (mulP K (mulP K cn ad) (mulP K bd cd))) =
      coeff K e (mulP K s (mulP K (mulP K cn bd) (mulP K ad cd))) := by
    have h : PEq K (mulP K (mulP K cn ad) (mulP K bd cd)) (mulP K (mulP K cn bd) (mulP K ad cd)) :=
      peq_trans K _ _ _ (pa K cn ad (mulP K bd cd))
        (peq_trans K _ _ _ (mul_congr_r K cn _ _ (pl K ad bd cd)) (peq_symm K _ _ (pa K cn bd (mulP K ad cd))))
    exact mul_congr_r K s _ _ h e
  rw [coeff_mulP_appR, coeff_mulP_negR, q1, q2, coeff_mulP_appR, coeff_mulP_appR, split_coeff, i1, i2, i3]
  exact sum_cancel K _ _ _

theorem mul_identity (s an ad bn bd cn cd : Pol R) :
    PEq K (mulP K s (addP (mulP K (mulP K an cn) (mulP K bd cd)) (negP K (mulP K (mulP K bn cn) (mulP K ad cd)))))
      (mulP K (mulP K cn cd) (mulP K s (addP (mulP K an bd) (negP K (mulP K bn ad))))) := by
  intro e
  have i1 : coeff K e (mulP K s (mulP K (mulP K an cn) (mulP K bd cd))) =
      coeff K e (mulP K (mulP K cn cd) (mulP K s (mulP K an bd))) :=
    peq_trans K _ _ _ (mul_congr_r K s _ _ (r4 K an cn bd cd)) (pl K s (mulP K cn cd) (mulP K an bd)) e
  have i3 : coeff K e (mulP K s (mulP K (mulP K bn cn) (mulP K ad cd))) =
      coeff K e (mulP K (mulP K cn cd) (mulP K s (mulP K bn ad))) :=
    peq_trans K _ _ _ (mul_congr_r K s _ _ (r4 K bn cn ad cd)) (pl K s (mulP K cn cd) (mulP K bn ad)) e
  rw [coeff_mulP_appR, coeff_mulP_negR, split_coeff, i1, i3]

theorem neg_mul_l (x y : Pol R) : PEq K (mulP K (negP K x) y) (negP K (mulP K x y)) := fun e => by
  rw [coeff_mulP_negL, coeff_negP]

theorem neg_identity (s an ad bn bd : Pol R) :
    PEq K (mulP K s (addP (mulP K (negP K an) bd) (negP K (mulP K (negP K bn) ad))))
      (negP K (mulP K s (addP (mulP K an bd) (negP K (mulP K bn ad))))) := by
  intro e
  rw [coeff_negP, coeff_mulP_appR, coeff_mulP_negR, coeff_mulP_appR, coeff_mulP_negR,
    mul_congr_r K s _ _ (neg_mul_l K an bd) e, mul_congr_r K s _ _ (neg_mul_l K bn ad) e,
    coeff_mulP_negR, coeff_mulP_negR, <- Found.Mot10.neg_add' K]

/-- A difference x - y with x and y of equal coefficients, times 1, has zero coefficients. -/
theorem zero_identity (x y : Pol R) (h : PEq K x y) :
    PEq K (mulP K (onePol K) (addP x (negP K y))) [] := fun e => by
  rw [coeff_one_mul, coeff_add, coeff_negP, h e, K.add_neg]
  rfl

end

section
variable {R : Type} (F : Fld R)

theorem locEq_add_l (V : AffVar (R := R)) (pt : List R) (a b c : Frac F pt) (h : LocEq F V pt a b) :
    LocEq F V pt (addF F pt a c) (addF F pt b c) := by
  have ⟨s, hs, I⟩ := h
  exact Exists.intro s (And.intro hs (inId_peq F.toCRing _ _ _
    (add_identity F.toCRing s a.num a.den b.num b.den c.num c.den) (inId_mul F.toCRing _ _ _ I)))

theorem locEq_mul_l (V : AffVar (R := R)) (pt : List R) (a b c : Frac F pt) (h : LocEq F V pt a b) :
    LocEq F V pt (mulF F pt a c) (mulF F pt b c) := by
  have ⟨s, hs, I⟩ := h
  exact Exists.intro s (And.intro hs (inId_peq F.toCRing _ _ _
    (mul_identity F.toCRing s a.num a.den b.num b.den c.num c.den) (inId_mul F.toCRing _ _ _ I)))

theorem locEq_neg (V : AffVar (R := R)) (pt : List R) (a b : Frac F pt) (h : LocEq F V pt a b) :
    LocEq F V pt (negF F pt a) (negF F pt b) := by
  have ⟨s, hs, I⟩ := h
  exact Exists.intro s (And.intro hs (inId_peq F.toCRing _ _ _
    (neg_identity F.toCRing s a.num a.den b.num b.den) (inId_neg F.toCRing _ _ I)))

theorem one_witness (V : AffVar (R := R)) (pt : List R) (a b : Frac F pt)
    (h : PEq F.toCRing (mulP F.toCRing a.num b.den) (mulP F.toCRing b.num a.den)) : LocEq F V pt a b := by
  refine Exists.intro (onePol F.toCRing) (And.intro ?_ ?_)
  · rw [eval_one]; exact F.one_ne_zero
  · exact inId_peq F.toCRing _ _ _ (zero_identity F.toCRing _ _ h) (inId_zero F.toCRing _)

theorem locEq_add_comm (V : AffVar (R := R)) (pt : List R) (a b : Frac F pt) :
    LocEq F V pt (addF F pt a b) (addF F pt b a) := by
  apply one_witness
  intro e
  have q1 : mulP F.toCRing (addP (mulP F.toCRing a.num b.den) (mulP F.toCRing b.num a.den)) (mulP F.toCRing b.den a.den) =
      addP (mulP F.toCRing (mulP F.toCRing a.num b.den) (mulP F.toCRing b.den a.den))
        (mulP F.toCRing (mulP F.toCRing b.num a.den) (mulP F.toCRing b.den a.den)) := mulP_app_l F.toCRing _ _ _
  have q2 : mulP F.toCRing (addP (mulP F.toCRing b.num a.den) (mulP F.toCRing a.num b.den)) (mulP F.toCRing a.den b.den) =
      addP (mulP F.toCRing (mulP F.toCRing b.num a.den) (mulP F.toCRing a.den b.den))
        (mulP F.toCRing (mulP F.toCRing a.num b.den) (mulP F.toCRing a.den b.den)) := mulP_app_l F.toCRing _ _ _
  show coeff F.toCRing e (mulP F.toCRing (addP (mulP F.toCRing a.num b.den) (mulP F.toCRing b.num a.den)) (mulP F.toCRing b.den a.den)) =
    coeff F.toCRing e (mulP F.toCRing (addP (mulP F.toCRing b.num a.den) (mulP F.toCRing a.num b.den)) (mulP F.toCRing a.den b.den))
  rw [q1, q2, coeff_add, coeff_add, mul_congr_r F.toCRing _ _ _ (pc F.toCRing b.den a.den) e,
    mul_congr_r F.toCRing (mulP F.toCRing b.num a.den) _ _ (pc F.toCRing b.den a.den) e, F.toCRing.add_comm]

theorem locEq_mul_comm (V : AffVar (R := R)) (pt : List R) (a b : Frac F pt) :
    LocEq F V pt (mulF F pt a b) (mulF F pt b a) := by
  apply one_witness
  show PEq F.toCRing (mulP F.toCRing (mulP F.toCRing a.num b.num) (mulP F.toCRing b.den a.den))
    (mulP F.toCRing (mulP F.toCRing b.num a.num) (mulP F.toCRing a.den b.den))
  exact peq_trans F.toCRing _ _ _ (mul_congr_l F.toCRing _ _ _ (pc F.toCRing a.num b.num))
    (mul_congr_r F.toCRing _ _ _ (pc F.toCRing b.den a.den))

theorem locEq_add_r (V : AffVar (R := R)) (pt : List R) (a b c : Frac F pt) (h : LocEq F V pt b c) :
    LocEq F V pt (addF F pt a b) (addF F pt a c) :=
  locEq_trans F V pt _ _ _ (locEq_add_comm F V pt a b)
    (locEq_trans F V pt _ _ _ (locEq_add_l F V pt b c a h) (locEq_add_comm F V pt c a))

theorem locEq_mul_r (V : AffVar (R := R)) (pt : List R) (a b c : Frac F pt) (h : LocEq F V pt b c) :
    LocEq F V pt (mulF F pt a b) (mulF F pt a c) :=
  locEq_trans F V pt _ _ _ (locEq_mul_comm F V pt a b)
    (locEq_trans F V pt _ _ _ (locEq_mul_l F V pt b c a h) (locEq_mul_comm F V pt c a))

theorem locEq_add (V : AffVar (R := R)) (pt : List R) (a a' b b' : Frac F pt)
    (ha : LocEq F V pt a a') (hb : LocEq F V pt b b') : LocEq F V pt (addF F pt a b) (addF F pt a' b') :=
  locEq_trans F V pt _ _ _ (locEq_add_l F V pt a a' b ha) (locEq_add_r F V pt a' b b' hb)

theorem locEq_mul (V : AffVar (R := R)) (pt : List R) (a a' b b' : Frac F pt)
    (ha : LocEq F V pt a a') (hb : LocEq F V pt b b') : LocEq F V pt (mulF F pt a b) (mulF F pt a' b') :=
  locEq_trans F V pt _ _ _ (locEq_mul_l F V pt a a' b ha) (locEq_mul_r F V pt a' b b' hb)

end

end Found.Mot16

#print axioms Found.Mot16.r4
#print axioms Found.Mot16.inId_zero
#print axioms Found.Mot16.sum_cancel
#print axioms Found.Mot16.add_identity
#print axioms Found.Mot16.mul_identity
#print axioms Found.Mot16.neg_mul_l
#print axioms Found.Mot16.neg_identity
#print axioms Found.Mot16.zero_identity
#print axioms Found.Mot16.locEq_add_l
#print axioms Found.Mot16.locEq_mul_l
#print axioms Found.Mot16.locEq_neg
#print axioms Found.Mot16.one_witness
#print axioms Found.Mot16.locEq_add_comm
#print axioms Found.Mot16.locEq_mul_comm
#print axioms Found.Mot16.locEq_add_r
#print axioms Found.Mot16.locEq_mul_r
#print axioms Found.Mot16.locEq_add
#print axioms Found.Mot16.locEq_mul
