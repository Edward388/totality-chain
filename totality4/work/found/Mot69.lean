/-
  T333 piece Mot69. found/Mot69 -- division by x - r for dense polynomials: the factor theorem,
  cancelling a factor x - r, and moving x - r through products (toward a common root of f and g
  when Res(f, g) = 0).

  lin r P = x P - r P. quot r h is synthetic division (quot (c :: d :: h) = h'(r) :: quot (d :: h)
  with h' = d :: h), and h = (x - r) quot r h + h(r) coefficientwise (factor); so h(r) = 0 gives
  h = (x - r) quot r h (root_factor), the quotient has one coefficient less (len_quot) and the same
  top coefficient (top_quot). If (x - r) P = 0 then P = 0 (cancel: P_i = r P_{i+1}, and P has
  finite length). x - r moves through sums and products (lin_congr, lin_add, lin_mul), and Horner
  evaluation only depends on the coefficients (ev_ext).
    * lin, quot; coef_lin, cons_split, factor, root_factor, len_quot, top_quot, cancel, neg_scal,
      mul_scal_r, mul_shift_r, mul_neg_r, lin_mul, lin_congr, lin_add, ev_nil_r, ev_ext.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot68

namespace Found.Mot69

open DetChain (CRing add_zero' mul_zero zero_mul' neg_mul_left neg_neg' neg_unique)
open Found.Mot53 (evalU)
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans)
open Found.Mot58 (addR negR scal mulR coef_add coef_neg coef_scal add_congr neg_congr scal_congr cons_congr
  mul_congr_l mul_congr_r)
open Found.Mot59 (shift_mul scal_mul' mul_add mul_comm')

section
variable {R : Type} (K : CRing R)

/-- x P - r P. -/
def lin (r : R) (P : List R) : List R := addR K (negR K (scal K r P)) (K.zero :: P)

/-- Synthetic division by x - r. -/
def quot (r : R) : List R -> List R
  | [] => []
  | [_] => []
  | _ :: d :: h => evalU K r (d :: h) :: quot r (d :: h)

theorem coef_lin (r : R) (P : List R) (i : Nat) :
    coef K (lin K r P) i = K.add (K.neg (K.mul r (coef K P i))) (coef K (K.zero :: P) i) := by
  show coef K (addR K (negR K (scal K r P)) (K.zero :: P)) i = _
  rw [coef_add, coef_neg, coef_scal]

theorem cons_split (q : R) (Q : List R) (i : Nat) :
    K.add (coef K (K.zero :: Q) i) (coef K [q] i) = coef K (q :: Q) i := by
  cases i with
  | zero => exact K.zero_add q
  | succ j => exact add_zero' K _

/-- h = (x - r) quot r h + h(r). -/
theorem factor (r : R) : forall h : List R, Ext K h (addR K (lin K r (quot K r h)) [evalU K r h])
  | [] => fun i => by
    show coef K [] i = coef K (addR K (lin K r []) [K.zero]) i
    rw [coef_add, coef_lin]
    show K.zero = K.add (K.add (K.neg (K.mul r K.zero)) (coef K [K.zero] i)) (coef K [K.zero] i)
    have z : forall j, coef K [K.zero] j = K.zero := fun j => by cases j <;> rfl
    rw [z i, mul_zero, DetN.neg_zero', K.zero_add, K.zero_add]
  | [c] => fun i => by
    show coef K [c] i = coef K (addR K (lin K r []) [K.add c (K.mul r K.zero)]) i
    rw [coef_add, coef_lin, mul_zero, add_zero']
    cases i with
    | zero =>
      show c = K.add (K.add (K.neg (K.mul r K.zero)) K.zero) c
      rw [mul_zero, DetN.neg_zero', K.zero_add, K.zero_add]
    | succ j =>
      show K.zero = K.add (K.add (K.neg (K.mul r K.zero)) K.zero) K.zero
      rw [mul_zero, DetN.neg_zero', K.zero_add, K.zero_add]
  | c :: d :: h => fun i => by
    have ih := factor r (d :: h)
    show coef K (c :: d :: h) i =
      coef K (addR K (lin K r (evalU K r (d :: h) :: quot K r (d :: h))) [K.add c (K.mul r (evalU K r (d :: h)))]) i
    rw [coef_add, coef_lin]
    cases i with
    | zero =>
      show c = K.add (K.add (K.neg (K.mul r (evalU K r (d :: h)))) K.zero) (K.add c (K.mul r (evalU K r (d :: h))))
      rw [add_zero', K.add_comm c, <- K.add_assoc, K.add_comm (K.neg _), K.add_neg, K.zero_add]
    | succ j =>
      show coef K (d :: h) j =
        K.add (K.add (K.neg (K.mul r (coef K (quot K r (d :: h)) j))) (coef K (evalU K r (d :: h) :: quot K r (d :: h)) j)) K.zero
      rw [add_zero', ih j, coef_add, coef_lin, K.add_assoc, cons_split]

theorem root_factor (r : R) (h : List R) (hr : evalU K r h = K.zero) : Ext K h (lin K r (quot K r h)) := fun i => by
  rw [factor K r h i, hr, coef_add]
  have z : coef K [K.zero] i = K.zero := by cases i <;> rfl
  rw [z, add_zero']

theorem len_quot (r : R) : forall h : List R, (quot K r h).length + 1 = h.length \/ h = []
  | [] => Or.inr rfl
  | [_] => Or.inl rfl
  | _ :: d :: h => by
    cases len_quot r (d :: h) with
    | inl e => exact Or.inl (congrArg Nat.succ e)
    | inr e => exact nomatch e

theorem len_quot2 (r : R) (h : List R) (k : Nat) (hl : h.length = k + 1) : (quot K r h).length = k := by
  cases len_quot K r h with
  | inl e => exact Nat.succ.inj (e.trans hl)
  | inr e =>
    rw [e] at hl
    exact nomatch hl

theorem coef_len' : forall (l : List R) (k : Nat), l.length <= k -> coef K l k = K.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, k + 1, h => coef_len' l k (Nat.le_of_succ_le_succ h)

/-- The quotient has the same top coefficient. -/
theorem top_quot (r : R) (h : List R) (k : Nat) (hl : h.length = k + 2) : coef K (quot K r h) k = coef K h (k + 1) := by
  rw [factor K r h (k + 1), coef_add, coef_lin]
  have e1 : coef K (quot K r h) (k + 1) = K.zero :=
    coef_len' K _ _ (Nat.le_of_eq (len_quot2 K r h (k + 1) hl))
  rw [e1, mul_zero, DetN.neg_zero', K.zero_add]
  show coef K (quot K r h) k = K.add (coef K (quot K r h) k) K.zero
  rw [add_zero']

/-- If (x - r) P = 0 then P = 0. -/
theorem cancel (r : R) (P : List R) (h : Ext K (lin K r P) []) : Ext K P [] := by
  have step : forall i, coef K P i = K.mul r (coef K P (i + 1)) := fun i => by
    have t := h (i + 1)
    rw [coef_lin] at t
    have t' : K.add (coef K P i) (K.neg (K.mul r (coef K P (i + 1)))) = K.zero := (K.add_comm _ _).trans t
    rw [neg_unique K _ _ t', neg_neg']
  have down : forall t i, P.length <= i + t -> coef K P i = K.zero := by
    intro t
    induction t with
    | zero => exact fun i hi => coef_len' K P i hi
    | succ t ih =>
      intro i hi
      rw [step i, ih (i + 1) (Nat.le_trans hi (Nat.le_of_eq (Nat.succ_add i t).symm)), mul_zero]
  exact fun i => down P.length i (Nat.le_add_left _ _)

theorem neg_scal (l : List R) : Ext K (negR K l) (scal K (K.neg K.one) l) := fun i => by
  rw [coef_neg, coef_scal, neg_mul_left, K.one_mul]

theorem mul_scal_r (c : R) (u P : List R) : Ext K (mulR K u (scal K c P)) (scal K c (mulR K u P)) :=
  ext_trans K _ _ _ (mul_comm' K u (scal K c P))
    (ext_trans K _ _ _ (scal_mul' K c u P) (scal_congr K c c _ _ rfl (mul_comm' K P u)))

theorem mul_shift_r (u P : List R) : Ext K (mulR K u (K.zero :: P)) (K.zero :: mulR K u P) :=
  ext_trans K _ _ _ (mul_comm' K u (K.zero :: P))
    (ext_trans K _ _ _ (shift_mul K P u) (cons_congr K _ _ _ _ rfl (mul_comm' K P u)))

theorem mul_neg_r (u X : List R) : Ext K (mulR K u (negR K X)) (negR K (mulR K u X)) :=
  ext_trans K _ _ _ (mul_congr_r K _ _ (neg_scal K X) u)
    (ext_trans K _ _ _ (mul_scal_r K _ u X) (ext_symm K _ _ (neg_scal K _)))

theorem lin_mul (r : R) (u P : List R) : Ext K (mulR K u (lin K r P)) (lin K r (mulR K u P)) :=
  ext_trans K _ _ _ (mul_add K _ _ u)
    (add_congr K _ _ _ _ (ext_trans K _ _ _ (mul_neg_r K u _) (neg_congr K _ _ (mul_scal_r K r u P)))
      (mul_shift_r K u P))

theorem lin_congr (r : R) (A B : List R) (h : Ext K A B) : Ext K (lin K r A) (lin K r B) := fun i => by
  rw [coef_lin, coef_lin, h i]
  cases i with
  | zero => rfl
  | succ j => exact congrArg (K.add _) (h j)

theorem lin_add (r : R) (A B : List R) : Ext K (lin K r (addR K A B)) (addR K (lin K r A) (lin K r B)) := fun i => by
  rw [coef_lin, coef_add, coef_add, coef_lin, coef_lin, K.distrib, DetN.neg_add']
  cases i with
  | zero =>
    show K.add (K.add (K.neg _) (K.neg _)) K.zero = K.add (K.add (K.neg _) K.zero) (K.add (K.neg _) K.zero)
    rw [add_zero', add_zero', add_zero']
  | succ j =>
    show K.add (K.add (K.neg _) (K.neg _)) (coef K (addR K A B) j) =
      K.add (K.add (K.neg _) (coef K A j)) (K.add (K.neg _) (coef K B j))
    rw [coef_add]
    exact DetChain.add_mid4 K _ _ _ _

theorem ev_nil_r (a : R) : forall p : List R, Ext K p [] -> evalU K a p = K.zero
  | [], _ => rfl
  | c :: p, h => by
    have hc : c = K.zero := h 0
    show K.add c (K.mul a (evalU K a p)) = K.zero
    rw [hc, ev_nil_r a p (fun i => h (i + 1)), mul_zero, K.zero_add]

/-- Evaluation only depends on the coefficients. -/
theorem ev_ext (a : R) : forall p q : List R, Ext K p q -> evalU K a p = evalU K a q
  | [], q, h => (ev_nil_r K a q (ext_symm K _ _ h)).symm
  | c :: p, [], h => ev_nil_r K a (c :: p) h
  | c :: p, d :: q, h => by
    have hc : c = d := h 0
    show K.add c (K.mul a (evalU K a p)) = K.add d (K.mul a (evalU K a q))
    rw [hc, ev_ext a p q (fun i => h (i + 1))]

end

end Found.Mot69

#print axioms Found.Mot69.coef_lin
#print axioms Found.Mot69.cons_split
#print axioms Found.Mot69.factor
#print axioms Found.Mot69.root_factor
#print axioms Found.Mot69.len_quot
#print axioms Found.Mot69.len_quot2
#print axioms Found.Mot69.coef_len'
#print axioms Found.Mot69.top_quot
#print axioms Found.Mot69.cancel
#print axioms Found.Mot69.neg_scal
#print axioms Found.Mot69.mul_scal_r
#print axioms Found.Mot69.mul_shift_r
#print axioms Found.Mot69.mul_neg_r
#print axioms Found.Mot69.lin_mul
#print axioms Found.Mot69.lin_congr
#print axioms Found.Mot69.lin_add
#print axioms Found.Mot69.ev_nil_r
#print axioms Found.Mot69.ev_ext
