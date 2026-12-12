/-
  T333 piece Mot59. found/Mot59 -- the ring laws of dense polynomials, up to coefficient
  equality (toward the polynomial ring as a commutative ring).

  With mulR (a :: p) q = a q + x (p q): multiplying a shift is shifting the product (shift_mul),
  scalars move out (scal_mul'), products distribute over sums on both sides (add_mul, mul_add),
  [1] is a unit (one_mul), a product with a list on the right unfolds (mul_nil_r, mul_cons_r), hence
  products commute (mul_comm') and associate (mul_assoc'), all as coefficient equalities.
    * add_lc, shift_mul, scal_mul', add_mul, mul_add, one_mul, mul_nil_r, mul_cons_r, mul_comm',
      mul_assoc'.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot58

namespace Found.Mot59

open DetChain (CRing add_zero' mul_zero zero_mul' right_distrib add_mid4)
open Found.Mot57 (coef Ext ext_symm ext_refl ext_trans)
open Found.Mot58 (addR scal mulR coef_add coef_scal add_congr scal_congr cons_congr)

section
variable {R : Type} (K : CRing R)

theorem add_lc (x y z : R) : K.add x (K.add y z) = K.add y (K.add x z) :=
  (K.add_assoc x y z).symm.trans ((congrArg (fun t => K.add t z) (K.add_comm x y)).trans (K.add_assoc y x z))

theorem shift_mul (l r : List R) : Ext K (mulR K (K.zero :: l) r) (K.zero :: mulR K l r) := fun i => by
  show coef K (addR K (scal K K.zero r) (K.zero :: mulR K l r)) i = coef K (K.zero :: mulR K l r) i
  rw [coef_add, coef_scal, zero_mul', K.zero_add]

theorem scal_mul' (c : R) (q : List R) : forall p : List R, Ext K (mulR K (scal K c p) q) (scal K c (mulR K p q))
  | [] => fun _ => rfl
  | a :: p => fun i => by
    have ih := scal_mul' c q p
    show coef K (addR K (scal K (K.mul c a) q) (K.zero :: mulR K (scal K c p) q)) i =
      coef K (scal K c (addR K (scal K a q) (K.zero :: mulR K p q))) i
    rw [coef_add, coef_scal, coef_scal, coef_add, coef_scal, K.distrib, K.mul_assoc]
    cases i with
    | zero =>
      show K.add _ K.zero = K.add _ (K.mul c K.zero)
      rw [mul_zero]
    | succ j =>
      show K.add _ (coef K (mulR K (scal K c p) q) j) = K.add _ (K.mul c (coef K (mulR K p q) j))
      rw [ih j, coef_scal]

theorem add_mul (r : List R) : forall p q : List R, Ext K (mulR K (addR K p q) r) (addR K (mulR K p r) (mulR K q r))
  | [], _ => fun _ => rfl
  | a :: p, [] => fun i => by
    show coef K (mulR K (a :: p) r) i = coef K (addR K (mulR K (a :: p) r) []) i
    rw [coef_add]
    exact (add_zero' K _).symm
  | a :: p, b :: q => fun i => by
    have ih := add_mul r p q
    show coef K (addR K (scal K (K.add a b) r) (K.zero :: mulR K (addR K p q) r)) i =
      coef K (addR K (addR K (scal K a r) (K.zero :: mulR K p r)) (addR K (scal K b r) (K.zero :: mulR K q r))) i
    rw [coef_add, coef_add, coef_add, coef_add, coef_scal, coef_scal, coef_scal, right_distrib]
    cases i with
    | zero =>
      show K.add (K.add _ _) K.zero = K.add (K.add _ K.zero) (K.add _ K.zero)
      rw [add_zero', add_zero', add_zero']
    | succ j =>
      show K.add (K.add _ _) (coef K (mulR K (addR K p q) r) j) =
        K.add (K.add _ (coef K (mulR K p r) j)) (K.add _ (coef K (mulR K q r) j))
      rw [ih j, coef_add]
      exact add_mid4 K _ _ _ _

theorem mul_add (q r : List R) : forall p : List R, Ext K (mulR K p (addR K q r)) (addR K (mulR K p q) (mulR K p r))
  | [] => fun _ => rfl
  | a :: p => fun i => by
    have ih := mul_add q r p
    show coef K (addR K (scal K a (addR K q r)) (K.zero :: mulR K p (addR K q r))) i =
      coef K (addR K (addR K (scal K a q) (K.zero :: mulR K p q)) (addR K (scal K a r) (K.zero :: mulR K p r))) i
    rw [coef_add, coef_add, coef_add, coef_add, coef_scal, coef_scal, coef_scal, coef_add, K.distrib]
    cases i with
    | zero =>
      show K.add (K.add _ _) K.zero = K.add (K.add _ K.zero) (K.add _ K.zero)
      rw [add_zero', add_zero', add_zero']
    | succ j =>
      show K.add (K.add _ _) (coef K (mulR K p (addR K q r)) j) =
        K.add (K.add _ (coef K (mulR K p q) j)) (K.add _ (coef K (mulR K p r) j))
      rw [ih j, coef_add]
      exact add_mid4 K _ _ _ _

theorem one_mul (q : List R) : Ext K (mulR K [K.one] q) q := fun i => by
  show coef K (addR K (scal K K.one q) [K.zero]) i = coef K q i
  rw [coef_add, coef_scal, K.one_mul]
  cases i with
  | zero => exact add_zero' K _
  | succ j => exact add_zero' K _

theorem mul_nil_r : forall q : List R, Ext K (mulR K q []) []
  | [] => fun _ => rfl
  | _ :: q => fun i => by
    show coef K (K.zero :: mulR K q []) i = K.zero
    cases i with
    | zero => rfl
    | succ j => exact mul_nil_r q j

theorem mul_cons_r (a : R) (p : List R) : forall q : List R,
    Ext K (mulR K q (a :: p)) (addR K (scal K a q) (K.zero :: mulR K q p))
  | [] => fun i => by
    show coef K [] i = coef K (K.zero :: []) i
    cases i with
    | zero => rfl
    | succ j => rfl
  | b :: q => fun i => by
    have ih := mul_cons_r a p q
    cases i with
    | zero =>
      show K.add (K.mul b a) K.zero = K.add (K.mul a b) K.zero
      rw [K.mul_comm]
    | succ j =>
      show coef K (addR K (scal K b p) (mulR K q (a :: p))) j =
        coef K (addR K (scal K a q) (addR K (scal K b p) (K.zero :: mulR K q p))) j
      rw [coef_add, ih j, coef_add, coef_add, coef_add]
      exact add_lc K _ _ _

theorem mul_comm' : forall p q : List R, Ext K (mulR K p q) (mulR K q p)
  | [], q => ext_symm K _ _ (mul_nil_r K q)
  | a :: p, q =>
    ext_trans K _ _ _ (add_congr K _ _ _ _ (ext_refl K (scal K a q)) (cons_congr K _ _ _ _ rfl (mul_comm' p q)))
      (ext_symm K _ _ (mul_cons_r K a p q))

theorem mul_assoc' (q r : List R) : forall p : List R, Ext K (mulR K (mulR K p q) r) (mulR K p (mulR K q r))
  | [] => fun _ => rfl
  | a :: p =>
    ext_trans K _ _ _ (add_mul K r (scal K a q) (K.zero :: mulR K p q))
      (add_congr K _ _ _ _ (scal_mul' K a r q)
        (ext_trans K _ _ _ (shift_mul K (mulR K p q) r) (cons_congr K _ _ _ _ rfl (mul_assoc' q r p))))

end

end Found.Mot59

#print axioms Found.Mot59.add_lc
#print axioms Found.Mot59.shift_mul
#print axioms Found.Mot59.scal_mul'
#print axioms Found.Mot59.add_mul
#print axioms Found.Mot59.mul_add
#print axioms Found.Mot59.one_mul
#print axioms Found.Mot59.mul_nil_r
#print axioms Found.Mot59.mul_cons_r
#print axioms Found.Mot59.mul_comm'
#print axioms Found.Mot59.mul_assoc'
