/-
  T333 piece Mot58. found/Mot58 -- sums, negatives and products of dense polynomials, read
  coefficient by coefficient (toward the polynomial ring as a commutative ring).

  addR adds coefficient lists entrywise, negR and scal map -a and c a over a list, and
  mulR (a :: p) q = a q + x (p q) (the shift by x is K.zero :: _). Coefficients of sums, negatives
  and scalar multiples are read off directly (coef_add, coef_neg, coef_scal). All four operations
  respect coefficient equality (add_congr, neg_congr, scal_congr, cons_congr, mul_congr_r,
  mul_congr_l; a list of zero coefficients times anything is zero, mul_zero_l).
    * addR, negR, scal, mulR;
    * coef_add, coef_neg, coef_scal, add_congr, neg_congr, scal_congr, cons_congr, mul_congr_r,
      mul_zero_l, mul_congr_l.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot57

namespace Found.Mot58

open DetChain (CRing add_zero' mul_zero zero_mul')
open Found.Mot57 (coef Ext ext_symm ext_refl)

section
variable {R : Type} (K : CRing R)

def addR : List R -> List R -> List R
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => K.add a b :: addR p q

def negR (l : List R) : List R := l.map K.neg

def scal (c : R) (l : List R) : List R := l.map (K.mul c)

def mulR : List R -> List R -> List R
  | [], _ => []
  | a :: p, q => addR K (scal K a q) (K.zero :: mulR p q)

theorem coef_add : forall (p q : List R) (i : Nat), coef K (addR K p q) i = K.add (coef K p i) (coef K q i)
  | [], q, i => (K.zero_add (coef K q i)).symm
  | a :: p, [], i => (add_zero' K (coef K (a :: p) i)).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: p, _ :: q, i + 1 => coef_add p q i

theorem coef_neg : forall (l : List R) (i : Nat), coef K (negR K l) i = K.neg (coef K l i)
  | [], _ => (DetN.neg_zero' K).symm
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => coef_neg l i

theorem coef_scal (c : R) : forall (l : List R) (i : Nat), coef K (scal K c l) i = K.mul c (coef K l i)
  | [], _ => (mul_zero K c).symm
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => coef_scal c l i

theorem add_congr (p p' q q' : List R) (hp : Ext K p p') (hq : Ext K q q') : Ext K (addR K p q) (addR K p' q') :=
  fun i => by rw [coef_add, coef_add, hp i, hq i]

theorem neg_congr (p p' : List R) (hp : Ext K p p') : Ext K (negR K p) (negR K p') :=
  fun i => by rw [coef_neg, coef_neg, hp i]

theorem scal_congr (c c' : R) (p p' : List R) (hc : c = c') (hp : Ext K p p') : Ext K (scal K c p) (scal K c' p') :=
  fun i => by rw [coef_scal, coef_scal, hp i, hc]

theorem cons_congr (a b : R) (p q : List R) (h : a = b) (hp : Ext K p q) : Ext K (a :: p) (b :: q)
  | 0 => h
  | i + 1 => hp i

theorem mul_congr_r (q q' : List R) (hq : Ext K q q') : forall p : List R, Ext K (mulR K p q) (mulR K p q')
  | [] => ext_refl K []
  | a :: p => add_congr K _ _ _ _ (scal_congr K a a q q' rfl hq) (cons_congr K _ _ _ _ rfl (mul_congr_r q q' hq p))

theorem mul_zero_l (q : List R) : forall p : List R, Ext K p [] -> Ext K (mulR K p q) []
  | [], _ => ext_refl K []
  | a :: p, h => fun i => by
    have h0 : a = K.zero := h 0
    have ih := mul_zero_l q p (fun j => h (j + 1))
    show coef K (addR K (scal K a q) (K.zero :: mulR K p q)) i = K.zero
    rw [coef_add, coef_scal, h0, zero_mul', K.zero_add]
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem mul_congr_l (q : List R) : forall p p' : List R, Ext K p p' -> Ext K (mulR K p q) (mulR K p' q)
  | [], p', h => ext_symm K _ _ (mul_zero_l K q p' (ext_symm K _ _ h))
  | a :: p, [], h => mul_zero_l K q (a :: p) h
  | a :: p, b :: p', h =>
    add_congr K _ _ _ _ (scal_congr K a b q q (h 0) (ext_refl K q))
      (cons_congr K _ _ _ _ rfl (mul_congr_l q p p' (fun i => h (i + 1))))

end

end Found.Mot58

#print axioms Found.Mot58.coef_add
#print axioms Found.Mot58.coef_neg
#print axioms Found.Mot58.coef_scal
#print axioms Found.Mot58.add_congr
#print axioms Found.Mot58.neg_congr
#print axioms Found.Mot58.scal_congr
#print axioms Found.Mot58.cons_congr
#print axioms Found.Mot58.mul_congr_r
#print axioms Found.Mot58.mul_zero_l
#print axioms Found.Mot58.mul_congr_l
