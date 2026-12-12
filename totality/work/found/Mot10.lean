/-
  T333 piece Mot10. found/Mot10 -- evaluation is a ring map, and fractions regular at a point
  (definition ladder toward intersection numbers, the standard conjectures and motives).

  Evaluating at a point respects sums, products and negatives of polynomials (evalM_addV,
  evalP_mulP, evalP_neg). Over a field a product of values nonzero at a point is nonzero
  (fld_nozd), so fractions f/g with g(pt) /= 0 are closed under sum, product and negation
  (Frac, addF, mulF, negF), and taking the value f(pt) g(pt)^(-1) is additive and multiplicative
  (valF_add, valF_mul). These fractions are the elements of the local ring at pt (identified
  modulo the ideal of the variety in Mot11).
    * mul4, neg_add', powR_add, evalM_addV, evalP_mulT, evalP_mulP, negP, evalP_neg, fld_nozd,
      Frac, addF, mulF, negF, valF, inv_mul, valF_add, valF_mul, valF_neg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot9

namespace Found.Mot10

open DetChain (CRing)
open Found.Mot1 (Fld Mon Pol addP addV mulT mulP)
open Found.Mot9 (powR evalM evalP evalP_add)

section
variable {R : Type} (K : CRing R)

theorem mul4 (a b c d : R) : K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := by
  rw [K.mul_assoc, <- K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, <- K.mul_assoc a c]

theorem neg_add' (a b : R) : K.add (K.neg a) (K.neg b) = K.neg (K.add a b) := by
  apply DetChain.neg_unique K
  rw [DetChain.add_mid4 K, DetChain.add_neg' K, DetChain.add_neg' K, K.zero_add]

theorem powR_add (c : R) (a : Nat) : forall b : Nat, powR K c (a + b) = K.mul (powR K c a) (powR K c b)
  | 0 => by
    show powR K c a = K.mul (powR K c a) K.one
    rw [K.mul_comm, K.one_mul]
  | b + 1 => by
    show K.mul c (powR K c (a + b)) = K.mul (powR K c a) (K.mul c (powR K c b))
    rw [powR_add c a b, <- K.mul_assoc, K.mul_comm c (powR K c a), K.mul_assoc]

theorem evalM_addV : forall (u v : Mon) (pt : List R), evalM K (addV u v) pt = K.mul (evalM K u pt) (evalM K v pt)
  | [], v, pt => (K.one_mul _).symm
  | a :: l, [], pt => by
    show evalM K (a :: l) pt = K.mul (evalM K (a :: l) pt) K.one
    rw [K.mul_comm, K.one_mul]
  | a :: l, b :: m, [] => by
    show K.mul (powR K K.zero (a + b)) (evalM K (addV l m) []) =
      K.mul (K.mul (powR K K.zero a) (evalM K l [])) (K.mul (powR K K.zero b) (evalM K m []))
    rw [powR_add, evalM_addV l m [], mul4]
  | a :: l, b :: m, c :: pt => by
    show K.mul (powR K c (a + b)) (evalM K (addV l m) pt) =
      K.mul (K.mul (powR K c a) (evalM K l pt)) (K.mul (powR K c b) (evalM K m pt))
    rw [powR_add, evalM_addV l m pt, mul4]

theorem evalP_mulT (t : R × Mon) (pt : List R) : forall q : Pol R,
    evalP K (mulT K t q) pt = K.mul (K.mul t.1 (evalM K t.2 pt)) (evalP K q pt)
  | [] => (DetChain.mul_zero K _).symm
  | s :: q => by
    show K.add (K.mul (K.mul t.1 s.1) (evalM K (addV t.2 s.2) pt)) (evalP K (mulT K t q) pt) =
      K.mul (K.mul t.1 (evalM K t.2 pt)) (K.add (K.mul s.1 (evalM K s.2 pt)) (evalP K q pt))
    rw [evalP_mulT t pt q, K.distrib, evalM_addV, mul4]

theorem evalP_mulP (pt : List R) : forall p q : Pol R, evalP K (mulP K p q) pt = K.mul (evalP K p pt) (evalP K q pt)
  | [], q => (DetChain.zero_mul' K _).symm
  | t :: p, q => by
    show evalP K (addP (mulT K t q) (mulP K p q)) pt =
      K.mul (K.add (K.mul t.1 (evalM K t.2 pt)) (evalP K p pt)) (evalP K q pt)
    rw [evalP_add, evalP_mulT, evalP_mulP pt p q, DetChain.right_distrib]

def negP (p : Pol R) : Pol R := p.map (fun t => (K.neg t.1, t.2))

theorem evalP_neg (pt : List R) : forall p : Pol R, evalP K (negP K p) pt = K.neg (evalP K p pt)
  | [] => by
    show K.zero = K.neg K.zero
    exact DetChain.neg_unique K K.zero K.zero (K.zero_add K.zero)
  | t :: p => by
    show K.add (K.mul (K.neg t.1) (evalM K t.2 pt)) (evalP K (negP K p) pt) =
      K.neg (K.add (K.mul t.1 (evalM K t.2 pt)) (evalP K p pt))
    rw [evalP_neg pt p, DetChain.neg_mul_left, neg_add']

end

section
variable {R : Type} (F : Fld R)

theorem fld_nozd (a b : R) (ha : a = F.zero -> False) (hb : b = F.zero -> False) :
    F.mul a b = F.zero -> False := by
  intro h
  apply hb
  have e : F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) F.zero := by rw [h]
  rw [<- F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv a ha, F.one_mul, DetChain.mul_zero F.toCRing] at e
  exact e

/-- A fraction num / den whose denominator does not vanish at the point pt. -/
structure Frac (pt : List R) where
  num : Pol R
  den : Pol R
  den_ne : evalP F.toCRing den pt = F.zero -> False

def addF (pt : List R) (a b : Frac F pt) : Frac F pt where
  num := addP (mulP F.toCRing a.num b.den) (mulP F.toCRing b.num a.den)
  den := mulP F.toCRing a.den b.den
  den_ne := by
    rw [evalP_mulP]
    exact fld_nozd F _ _ a.den_ne b.den_ne

def mulF (pt : List R) (a b : Frac F pt) : Frac F pt where
  num := mulP F.toCRing a.num b.num
  den := mulP F.toCRing a.den b.den
  den_ne := by
    rw [evalP_mulP]
    exact fld_nozd F _ _ a.den_ne b.den_ne

def negF (pt : List R) (a : Frac F pt) : Frac F pt where
  num := negP F.toCRing a.num
  den := a.den
  den_ne := a.den_ne

/-- The value of a fraction at its point. -/
def valF (pt : List R) (a : Frac F pt) : R :=
  F.mul (evalP F.toCRing a.num pt) (F.inv (evalP F.toCRing a.den pt))

theorem inv_mul (a b : R) (ha : a = F.zero -> False) (hb : b = F.zero -> False) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  have hab := fld_nozd F a b ha hb
  have e1 : F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) = F.one := by
    rw [mul4 F.toCRing, F.mul_inv a ha, F.mul_inv b hb, F.one_mul]
  have e2 := F.mul_inv _ hab
  -- both are inverses of a b
  have : F.mul (F.inv (F.mul a b)) (F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b))) =
      F.mul (F.inv (F.mul a b)) F.one := by rw [e1]
  rw [<- F.mul_assoc, F.mul_comm (F.inv (F.mul a b)) (F.mul a b), e2, F.one_mul,
    F.mul_comm _ F.one, F.one_mul] at this
  exact this.symm

theorem valF_mul (pt : List R) (a b : Frac F pt) : valF F pt (mulF F pt a b) = F.mul (valF F pt a) (valF F pt b) := by
  show F.mul (evalP F.toCRing (mulP F.toCRing a.num b.num) pt) (F.inv (evalP F.toCRing (mulP F.toCRing a.den b.den) pt)) = _
  rw [evalP_mulP, evalP_mulP, inv_mul F _ _ a.den_ne b.den_ne, mul4 F.toCRing]
  rfl

theorem valF_add (pt : List R) (a b : Frac F pt) : valF F pt (addF F pt a b) = F.add (valF F pt a) (valF F pt b) := by
  show F.mul (evalP F.toCRing (addP (mulP F.toCRing a.num b.den) (mulP F.toCRing b.num a.den)) pt)
    (F.inv (evalP F.toCRing (mulP F.toCRing a.den b.den) pt)) = _
  rw [evalP_add, evalP_mulP, evalP_mulP, evalP_mulP, inv_mul F _ _ a.den_ne b.den_ne,
    DetChain.right_distrib F.toCRing]
  have hb : F.mul (evalP F.toCRing b.den pt) (F.inv (evalP F.toCRing b.den pt)) = F.one := F.mul_inv _ b.den_ne
  have ha : F.mul (evalP F.toCRing a.den pt) (F.inv (evalP F.toCRing a.den pt)) = F.one := F.mul_inv _ a.den_ne
  rw [mul4 F.toCRing, hb, F.mul_comm _ F.one, F.one_mul, F.mul_comm (F.inv (evalP F.toCRing a.den pt)),
    mul4 F.toCRing, ha, F.mul_comm _ F.one, F.one_mul]
  rfl

theorem valF_neg (pt : List R) (a : Frac F pt) : valF F pt (negF F pt a) = F.neg (valF F pt a) := by
  show F.mul (evalP F.toCRing (negP F.toCRing a.num) pt) (F.inv (evalP F.toCRing a.den pt)) = _
  rw [evalP_neg, DetChain.neg_mul_left]
  rfl

end

end Found.Mot10

#print axioms Found.Mot10.mul4
#print axioms Found.Mot10.neg_add'
#print axioms Found.Mot10.powR_add
#print axioms Found.Mot10.evalM_addV
#print axioms Found.Mot10.evalP_mulT
#print axioms Found.Mot10.evalP_mulP
#print axioms Found.Mot10.evalP_neg
#print axioms Found.Mot10.fld_nozd
#print axioms Found.Mot10.inv_mul
#print axioms Found.Mot10.valF_mul
#print axioms Found.Mot10.valF_add
#print axioms Found.Mot10.valF_neg
