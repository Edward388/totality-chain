/-
  T330 piece 3313. found/Pnp3313 -- chain 3, step C3-7 s4 (18t-11h-1): window 4's integer polynomials as TL terms.
  The SYM list symS of window 4 (AccSumSym) is built from polynomials PolI = List (Int x List Nat) with integer
  coefficients. TL has only natural numbers, so a coefficient is a pair (a, b) read as subNatNat a b = a - b (dI), and a
  polynomial is a list of (pair, monomial) entries read back by decP. Products of pairs are pairs (pmulT, dI_pmul by
  LibInt.mul_sNN). On this encoding the constant, the variable, scaling (scI), one-monomial products (mulC), full
  products (mulI) and sums (append) are TL terms whose read-back is window 4's operation (den_constT, den_varT,
  den_scT, den_mulCT, den_mulIT, den_appP). The positive and negative parts of a read-back coefficient are the truncated
  differences a - b and b - a (toNat_sNN, toNat_neg_sNN), which is what posL and negL use.
    * cpTy, cTy, pTy, dI, decC, decP, decP_app, pmulT, den_pmulT, constT, den_constT, varT, den_varT, scT, sc_aux, den_scT,
      mulCT, mc_aux, den_mulCT, mulIT, mi_aux, den_mulIT, den_appP, toNat_sNN, toNat_neg_sNN.
  CIC dependence: none.
-/
import found.Pnp3150
import found.Pnp3048
import lib.acc.AccGateI
import lib.IntRing
namespace Found.Pnp3313
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp2987 (ren wk1 den_wk1)
open Found.Pnp2989 (appT den_app)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3150 (mapGT den_mapGT bindGT den_bindGT)
open LibAccFqRounds (mapL bindL)
open LibAccGateI (constI varI scI mulC mulI)

/-- a coefficient: a pair read as a - b. -/
def cpTy : Ty := .prod .nat .nat
/-- one entry: coefficient and monomial. -/
def cTy : Ty := .prod cpTy (.list .nat)
/-- a polynomial. -/
def pTy : Ty := .list cTy

def dI (x : Nat × Nat) : Int := Int.subNatNat x.1 x.2

def decC (x : (Nat × Nat) × List Nat) : Int × List Nat := (dI x.1, x.2)

def decP (l : List ((Nat × Nat) × List Nat)) : List (Int × List Nat) := mapL decC l

theorem decP_app : forall (a b : List ((Nat × Nat) × List Nat)), decP (a ++ b) = decP a ++ decP b
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (decC x)) (decP_app a b)

variable {G : List Ty}

/-- the product of two coefficient pairs. -/
def pmulT (x y : Tm G cpTy) : Tm G cpTy :=
  .pair (addT (mulT (.fst x) (.fst y)) (mulT (.snd x) (.snd y))) (addT (mulT (.fst x) (.snd y)) (mulT (.snd x) (.fst y)))

theorem den_pmulT (x y : Tm G cpTy) (r : Env G) : dI (den (pmulT x y) r) = dI (den x r) * dI (den y r) := by
  show Int.subNatNat (den (addT (mulT (.fst x) (.fst y)) (mulT (.snd x) (.snd y))) r)
      (den (addT (mulT (.fst x) (.snd y)) (mulT (.snd x) (.fst y))) r) = _
  rw [den_add, den_add, den_mulT, den_mulT, den_mulT, den_mulT]
  exact (LibInt.mul_sNN (den x r).1 (den x r).2 (den y r).1 (den y r).2).symm

def constT (a : Tm G cpTy) : Tm G pTy := .cons (.pair a .nil) .nil

theorem den_constT (a : Tm G cpTy) (r : Env G) : decP (den (constT a) r) = constI (dI (den a r)) := rfl

def varT (y : Tm G .nat) : Tm G pTy := .cons (.pair (.pair (.succ .zero) .zero) (.cons y .nil)) .nil

theorem den_varT (y : Tm G .nat) (r : Env G) : decP (den (varT y) r) = varI (den y r) := rfl

/-- scaling by a coefficient. -/
def scT (c : Tm G cpTy) (P : Tm G pTy) : Tm G pTy :=
  mapGT (.pair (pmulT (ren c (wk1 cTy)) (.fst (.var .z))) (.snd (.var .z))) P

theorem sc_aux (f : (Nat × Nat) × List Nat -> (Nat × Nat) × List Nat) (c : Int)
    (hf : forall x, decC (f x) = (c * dI x.1, x.2)) : forall l, decP (mapL f l) = scI c (decP l)
  | [] => rfl
  | x :: l => by
    show decC (f x) :: decP (mapL f l) = (c * dI x.1, x.2) :: scI c (decP l)
    rw [hf x, sc_aux f c hf l]

theorem den_scT (c : Tm G cpTy) (P : Tm G pTy) (r : Env G) :
    decP (den (scT c P) r) = scI (dI (den c r)) (decP (den P r)) := by
  refine (congrArg decP (den_mapGT _ P r)).trans ?_
  refine sc_aux _ (dI (den c r)) (fun x => ?_) (den P r)
  show (dI (den (pmulT (G := cTy :: G) (ren c (wk1 cTy)) (.fst (.var .z))) (Env.cons x r)), x.2) = (dI (den c r) * dI x.1, x.2)
  rw [den_pmulT]
  exact congrArg (fun z => (dI z * dI x.1, x.2)) (den_wk1 cTy c r x)

/-- the product of one entry with a polynomial. -/
def mulCT (t : Tm G cTy) (s : Tm G pTy) : Tm G pTy :=
  mapGT (.pair (pmulT (.fst (ren t (wk1 cTy))) (.fst (.var .z))) (appT (.snd (ren t (wk1 cTy))) (.snd (.var .z)))) s

theorem mc_aux (f : (Nat × Nat) × List Nat -> (Nat × Nat) × List Nat) (c : Int) (ms : List Nat)
    (hf : forall x, decC (f x) = (c * dI x.1, ms ++ x.2)) : forall l, decP (mapL f l) = mulC c ms (decP l)
  | [] => rfl
  | x :: l => by
    show decC (f x) :: decP (mapL f l) = (c * dI x.1, ms ++ x.2) :: mulC c ms (decP l)
    rw [hf x, mc_aux f c ms hf l]

theorem den_mulCT (t : Tm G cTy) (s : Tm G pTy) (r : Env G) :
    decP (den (mulCT t s) r) = mulC (dI (den t r).1) (den t r).2 (decP (den s r)) := by
  refine (congrArg decP (den_mapGT _ s r)).trans ?_
  refine mc_aux _ (dI (den t r).1) (den t r).2 (fun x => ?_) (den s r)
  have hw := den_wk1 cTy t r x
  show (dI (den (pmulT (G := cTy :: G) (.fst (ren t (wk1 cTy))) (.fst (.var .z))) (Env.cons x r)),
      den (appT (G := cTy :: G) (t := .nat) (.snd (ren t (wk1 cTy))) (.snd (.var .z))) (Env.cons x r)) =
    (dI (den t r).1 * dI x.1, List.append (den t r).2 x.2)
  rw [den_pmulT, den_app]
  show (dI (den (ren t (wk1 cTy)) (Env.cons x r)).1 * dI x.1, List.append (den (ren t (wk1 cTy)) (Env.cons x r)).2 x.2) = _
  rw [hw]

/-- the product of two polynomials. -/
def mulIT (R S : Tm G pTy) : Tm G pTy := bindGT (mulCT (.var .z) (ren S (wk1 cTy))) R

theorem mi_aux (g : (Nat × Nat) × List Nat -> List ((Nat × Nat) × List Nat)) (S : List (Int × List Nat))
    (hg : forall x, decP (g x) = mulC (dI x.1) x.2 S) : forall l, decP (bindL g l) = mulI (decP l) S
  | [] => rfl
  | x :: l => by
    show decP (g x ++ bindL g l) = mulC (dI x.1) x.2 S ++ mulI (decP l) S
    rw [decP_app, hg x, mi_aux g S hg l]

theorem den_mulIT (R S : Tm G pTy) (r : Env G) :
    decP (den (mulIT R S) r) = mulI (decP (den R r)) (decP (den S r)) := by
  refine (congrArg decP (den_bindGT _ R r)).trans ?_
  refine mi_aux _ (decP (den S r)) (fun x => ?_) (den R r)
  refine (den_mulCT (G := cTy :: G) (.var .z) (ren S (wk1 cTy)) (Env.cons x r)).trans ?_
  rw [den_wk1 cTy S r x]
  rfl

theorem den_appP (a b : Tm G pTy) (r : Env G) : decP (den (appT (t := cTy) a b) r) = decP (den a r) ++ decP (den b r) :=
  (congrArg decP (den_app (t := cTy) a b r)).trans (decP_app (den a r) (den b r))

/-- **the positive part of a - b is the truncated difference.** -/
theorem toNat_sNN : forall a b : Nat, (Int.subNatNat a b).toNat = a - b
  | a, 0 => by rw [LibInt.sNN_zero]; rfl
  | 0, b + 1 => by rw [LibInt.sNN_zero_left, LibInt.nzero_sub]; rfl
  | a + 1, b + 1 => by
    have e := LibInt.sNN_add_k a b 1
    rw [e, LibInt.nsub_succ_succ]
    exact toNat_sNN a b

theorem toNat_neg_sNN (a b : Nat) : (-(Int.subNatNat a b)).toNat = b - a := by
  rw [LibInt.neg_sNN]
  exact toNat_sNN b a

end Found.Pnp3313

#print axioms Found.Pnp3313.decP_app
#print axioms Found.Pnp3313.den_pmulT
#print axioms Found.Pnp3313.den_constT
#print axioms Found.Pnp3313.den_varT
#print axioms Found.Pnp3313.sc_aux
#print axioms Found.Pnp3313.den_scT
#print axioms Found.Pnp3313.mc_aux
#print axioms Found.Pnp3313.den_mulCT
#print axioms Found.Pnp3313.mi_aux
#print axioms Found.Pnp3313.den_mulIT
#print axioms Found.Pnp3313.den_appP
#print axioms Found.Pnp3313.toNat_sNN
#print axioms Found.Pnp3313.toNat_neg_sNN
