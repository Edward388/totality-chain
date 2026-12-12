/-
  T333 piece Mot1. found/Mot1 -- fields and polynomials in several variables (first rung of the
  definition ladder toward the standard conjectures and the category of motives).

  Fld R: a commutative ring (DetChain.CRing) with an inverse on nonzero elements, 1 /= 0 and a
  Boolean equality test that decides equality (so coefficients of polynomials can be compared).
  A polynomial over R is a list of terms (coefficient, exponent vector). Two polynomials are equal
  when their coefficient functions agree at every exponent vector (coefficients of equal exponent
  vectors add up). A polynomial is homogeneous of degree d when every exponent vector with a
  nonzero coefficient has total degree d.
    * Fld, Mon, Pol, coeff, PEq, addP, mulT, mulP, tdeg, Homog;
    * coeff_nil, coeff_cons, coeff_add, peq_refl, peq_symm, peq_trans, homog_nil, homog_add.
  Written with ASCII forms only. CIC dependence: none.
-/
import DetChain

namespace Found.Mot1

open DetChain (CRing)

/-- A field: a commutative ring with inverses of nonzero elements and decidable equality. -/
structure Fld (R : Type) extends CRing R where
  inv : R -> R
  one_ne_zero : one = zero -> False
  mul_inv : forall a, (a = zero -> False) -> mul a (inv a) = one
  beq : R -> R -> Bool
  beq_iff_l : forall a b, beq a b = true -> a = b
  beq_iff_r : forall a b, a = b -> beq a b = true

section
variable {R : Type} (K : CRing R)

/-- An exponent vector (one exponent per variable). -/
abbrev Mon := List Nat

/-- A polynomial: a list of terms. -/
abbrev Pol (R : Type) := List (R × Mon)

def natEqL : List Nat -> List Nat -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => Nat.beq a b && natEqL l m

/-- The coefficient of the exponent vector e. -/
def coeff (e : Mon) : Pol R -> R
  | [] => K.zero
  | t :: p => K.add (selC (natEqL t.2 e) t.1 K.zero) (coeff e p)
where selC : Bool -> R -> R -> R
  | true, a, _ => a
  | false, _, b => b

/-- Equality of polynomials: equal coefficients everywhere. -/
def PEq (p q : Pol R) : Prop := forall e, coeff K e p = coeff K e q

def addP (p q : Pol R) : Pol R := p ++ q

def addV : List Nat -> List Nat -> List Nat
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: addV l m

def mulT (t : R × Mon) : Pol R -> Pol R
  | [] => []
  | s :: p => (K.mul t.1 s.1, addV t.2 s.2) :: mulT t p

def mulP : Pol R -> Pol R -> Pol R
  | [], _ => []
  | t :: p, q => mulT K t q ++ mulP p q

def tdeg : Mon -> Nat
  | [] => 0
  | a :: l => a + tdeg l

/-- Homogeneous of degree d: every exponent vector with a nonzero coefficient has degree d. -/
def Homog (d : Nat) (p : Pol R) : Prop := forall e, (coeff K e p = K.zero -> False) -> tdeg e = d

theorem coeff_nil (e : Mon) : coeff K e ([] : Pol R) = K.zero := rfl

theorem coeff_cons (e : Mon) (t : R × Mon) (p : Pol R) :
    coeff K e (t :: p) = K.add (coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p) := rfl

theorem coeff_add (e : Mon) : forall p q : Pol R, coeff K e (addP p q) = K.add (coeff K e p) (coeff K e q)
  | [], q => (K.zero_add _).symm
  | t :: p, q => by
    show K.add _ (coeff K e (addP p q)) = K.add (K.add _ (coeff K e p)) (coeff K e q)
    rw [coeff_add e p q, K.add_assoc]

theorem peq_refl (p : Pol R) : PEq K p p := fun _ => rfl
theorem peq_symm (p q : Pol R) (h : PEq K p q) : PEq K q p := fun e => (h e).symm
theorem peq_trans (p q r : Pol R) (h1 : PEq K p q) (h2 : PEq K q r) : PEq K p r := fun e => (h1 e).trans (h2 e)

theorem homog_nil (d : Nat) : Homog K d ([] : Pol R) := fun _ h => absurd rfl h

end

/-- Homogeneity of degree d is closed under sums (over a field, by the equality test). -/
theorem homog_add {R : Type} (F : Fld R) (d : Nat) (p q : Pol R) (hp : Homog F.toCRing d p)
    (hq : Homog F.toCRing d q) : Homog F.toCRing d (addP p q) := by
  intro e he
  rw [coeff_add] at he
  cases hb : F.beq (coeff F.toCRing e p) F.zero with
  | true =>
    have h0 := F.beq_iff_l _ _ hb
    rw [h0, F.zero_add] at he
    exact hq e he
  | false =>
    exact hp e (fun h0 => by
      have t := F.beq_iff_r _ _ h0
      rw [hb] at t
      exact Bool.noConfusion t)

end Found.Mot1

#print axioms Found.Mot1.coeff_nil
#print axioms Found.Mot1.coeff_cons
#print axioms Found.Mot1.coeff_add
#print axioms Found.Mot1.peq_refl
#print axioms Found.Mot1.peq_symm
#print axioms Found.Mot1.peq_trans
#print axioms Found.Mot1.homog_nil
#print axioms Found.Mot1.homog_add
