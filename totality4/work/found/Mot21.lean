/-
  T333 piece Mot21. found/Mot21 -- the shift applied to constants, to lifted polynomials and to
  x_0 + c (definition ladder toward intersection numbers, the standard conjectures and motives).

  Shifting fixes constants (shP_const). Shifting a lifted polynomial by d is lifting the shift by
  the tail of d (shP_lift), up to trailing zeros. Shifting x_0 + c by d gives x_0 + (d_0 + c)
  (shP_lin). Powers respect PEqN (pow_congrN). These are the steps for undoing a shift (Mot22).
    * sel3, shP_const, shP_lift, shP_lin, pow_congrN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot20

namespace Found.Mot21

open DetChain (CRing)
open Found.Mot1 (Mon Pol PEq addP mulP coeff_add natEqL peq_trans)
open Found.Mot13 (onePol)
open Found.Mot17 (liftP powP shM shP linX hd0 tl)
open Found.Mot18 (one_l one_r coeff_scal sel_scal lift_app lift_mul)
open Found.Mot19 (PEqN peqN_refl peqN_symm peqN_trans peqN_of_peq peqN_mul peqN_add)
open Found.Mot20 (const_nrm)

section
variable {R : Type} (K : CRing R)

theorem sel3 (b : Bool) (s x y : R) :
    K.add s (K.add (Found.Mot1.coeff.selC b x K.zero) (K.add (Found.Mot1.coeff.selC b y K.zero) K.zero)) =
      K.add s (K.add (Found.Mot1.coeff.selC b (K.add x y) K.zero) K.zero) := by
  cases b with
  | true => exact congrArg (K.add s) (K.add_assoc x y K.zero).symm
  | false => exact congrArg (K.add s) (((K.zero_add _).trans (K.zero_add _)).trans (K.zero_add _).symm)

/-- Shifting fixes constants. -/
theorem shP_const (d : List R) (c : R) : PEq K (shP K d [(c, [])]) [(c, [])] := fun e => by
  show Found.Mot1.coeff K e (addP (mulP K [(c, [])] (onePol K)) []) = _
  rw [coeff_add, coeff_scal]
  show K.add (K.mul c (K.add (Found.Mot1.coeff.selC (natEqL [] e) K.one K.zero) K.zero)) K.zero =
    K.add (Found.Mot1.coeff.selC (natEqL [] e) c K.zero) K.zero
  rw [DetChain.add_zero' K (K.mul c _), DetChain.add_zero' K (Found.Mot1.coeff.selC (natEqL [] e) K.one K.zero),
    DetChain.add_zero' K (Found.Mot1.coeff.selC (natEqL [] e) c K.zero), sel_scal K _ c]

/-- Shifting a lifted polynomial is lifting the shift by the tail. -/
theorem shP_lift (d : List R) : forall S : Pol R, PEqN K (shP K d (liftP S)) (liftP (shP K (tl d) S))
  | [] => peqN_refl K _
  | t :: S => by
    have q : liftP (shP K (tl d) (t :: S)) =
        addP (mulP K [(t.1, [0])] (liftP (shM K t.2 (tl d)))) (liftP (shP K (tl d) S)) := by
      show liftP (mulP K [(t.1, [])] (shM K t.2 (tl d)) ++ shP K (tl d) S) = _
      rw [lift_app, lift_mul]
      rfl
    rw [q]
    show PEqN K (addP (mulP K [(t.1, [])] (mulP K (onePol K) (liftP (shM K t.2 (tl d))))) (shP K d (liftP S))) _
    exact peqN_add K _ _ _ _
      (peqN_mul K _ _ _ _ (peqN_symm K _ _ (const_nrm K t.1)) (peqN_of_peq K _ _ (one_l K _)))
      (shP_lift d S)

/-- Shifting x_0 + c by d gives x_0 + (d_0 + c). -/
theorem shP_lin (d : List R) (c : R) : PEqN K (shP K d (linX K c)) (linX K (K.add (hd0 K d) c)) := by
  have X1 : PEqN K (mulP K [(K.one, [])] (shM K [1] d)) (linX K (hd0 K d)) := by
    show PEqN K (mulP K (onePol K) (mulP K (mulP K (linX K (hd0 K d)) (onePol K)) (liftP (onePol K)))) _
    exact peqN_trans K _ _ _ (peqN_of_peq K _ _ (one_l K _))
      (peqN_trans K _ _ _ (peqN_mul K _ _ _ _ (peqN_refl K _) (const_nrm K K.one))
        (peqN_of_peq K _ _ (peq_trans K _ _ _ (one_r K _) (one_r K _))))
  have X2 : PEqN K (shP K d [(c, [])]) [(c, [])] := peqN_of_peq K _ _ (shP_const K d c)
  have Y : PEq K (addP (linX K (hd0 K d)) [(c, [])]) (linX K (K.add (hd0 K d) c)) := fun e =>
    sel3 K (natEqL [] e) (Found.Mot1.coeff.selC (natEqL [1] e) K.one K.zero) (hd0 K d) c
  show PEqN K (addP (mulP K [(K.one, [])] (shM K [1] d)) (shP K d [(c, [])])) _
  exact peqN_trans K _ _ _ (peqN_add K _ _ _ _ X1 X2) (peqN_of_peq K _ _ Y)

theorem pow_congrN (X Y : Pol R) (h : PEqN K X Y) : forall a : Nat, PEqN K (powP K X a) (powP K Y a)
  | 0 => peqN_refl K _
  | a + 1 => peqN_mul K _ _ _ _ h (pow_congrN X Y h a)

end

end Found.Mot21

#print axioms Found.Mot21.sel3
#print axioms Found.Mot21.shP_const
#print axioms Found.Mot21.shP_lift
#print axioms Found.Mot21.shP_lin
#print axioms Found.Mot21.pow_congrN
