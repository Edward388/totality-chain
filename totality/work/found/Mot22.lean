/-
  T333 piece Mot22. found/Mot22 -- undoing the shift to the origin (definition ladder toward
  intersection numbers, the standard conjectures and motives).

  With -c the coordinatewise negation of c, shifting by -c undoes shifting by c up to trailing
  zero exponents: shP (-c) (shP c p) and p have the same coefficients after normalising
  (shP_inv). By induction on the monomial: x_0 + c_0 shifted by -c_0 is x_0 + 0, whose a-th power
  is x_0^a (lin0, x_pow, shP_pow); the lifted rest is undone by induction (shP_lift); the product
  of x_0^a and the lifted x^v is x^(a :: v) (mono_inv). Together with Mot18 the shift is a ring
  isomorphism up to PEqN, so the local ring at pt corresponds to the local ring at the origin.
    * negL;
    * hd_neg, tl_neg, sel_zz, lin0, x_pow, shP_pow, mono_inv, shP_inv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot21

namespace Found.Mot22

open DetChain (CRing)
open Found.Mot1 (Mon Pol PEq addP mulP coeff_add natEqL)
open Found.Mot13 (onePol neg_zero')
open Found.Mot17 (liftP powP shM shP linX hd0 tl mul_one')
open Found.Mot18 (shP_mul shP_app)
open Found.Mot19 (PEqN peqN_refl peqN_symm peqN_trans peqN_of_peq peqN_mul peqN_add)
open Found.Mot20 (const_nrm lift_congrN)
open Found.Mot21 (shP_const shP_lift shP_lin pow_congrN)

section
variable {R : Type} (K : CRing R)

def negL (c : List R) : List R := c.map K.neg

theorem hd_neg : forall c : List R, hd0 K (negL K c) = K.neg (hd0 K c)
  | [] => (neg_zero' K).symm
  | _ :: _ => rfl

theorem tl_neg : forall c : List R, tl (negL K c) = negL K (tl c)
  | [] => rfl
  | _ :: _ => rfl

theorem sel_zz : forall b : Bool, Found.Mot1.coeff.selC b K.zero K.zero = K.zero
  | true => rfl
  | false => rfl

theorem lin0 : PEq K (linX K K.zero) [(K.one, [1])] := fun e => by
  show K.add (Found.Mot1.coeff.selC (natEqL [1] e) K.one K.zero)
      (K.add (Found.Mot1.coeff.selC (natEqL [] e) K.zero K.zero) K.zero) =
    K.add (Found.Mot1.coeff.selC (natEqL [1] e) K.one K.zero) K.zero
  rw [sel_zz, K.zero_add]

theorem x_pow : forall a : Nat, PEqN K (powP K [(K.one, [1])] a) [(K.one, [a])]
  | 0 => peqN_symm K _ _ (const_nrm K K.one)
  | a + 1 => by
    have h : PEq K (mulP K [(K.one, [1])] [(K.one, [a])]) [(K.one, [a + 1])] := fun e => by
      show Found.Mot1.coeff K e (addP [(K.mul K.one K.one, [1 + a])] []) = _
      rw [Nat.add_comm 1 a, coeff_add, K.one_mul]
      exact DetChain.add_zero' K _
    exact peqN_trans K _ _ _ (peqN_mul K _ _ _ _ (peqN_refl K _) (x_pow a)) (peqN_of_peq K _ _ h)

theorem shP_pow (d : List R) (L : Pol R) : forall a : Nat, PEqN K (shP K d (powP K L a)) (powP K (shP K d L) a)
  | 0 => peqN_of_peq K _ _ (shP_const K d K.one)
  | a + 1 => peqN_trans K _ _ _ (peqN_of_peq K _ _ (shP_mul K d (powP K L a) L))
      (peqN_mul K _ _ _ _ (peqN_refl K _) (shP_pow d L a))

theorem mono_inv : forall (m : Mon) (c : List R), PEqN K (shP K (negL K c) (shM K m c)) [(K.one, m)]
  | [], _ => peqN_of_peq K _ _ (shP_const K _ K.one)
  | a :: v, c => by
    show PEqN K (shP K (negL K c) (mulP K (powP K (linX K (hd0 K c)) a) (liftP (shM K v (tl c))))) _
    have s1 := peqN_of_peq K _ _ (shP_mul K (negL K c) (liftP (shM K v (tl c))) (powP K (linX K (hd0 K c)) a))
    have l1 := shP_lin K (negL K c) (hd0 K c)
    rw [hd_neg, DetChain.add_neg' K] at l1
    have p1 : PEqN K (shP K (negL K c) (powP K (linX K (hd0 K c)) a)) [(K.one, [a])] :=
      peqN_trans K _ _ _ (shP_pow K _ _ a)
        (peqN_trans K _ _ _ (pow_congrN K _ _ (peqN_trans K _ _ _ l1 (peqN_of_peq K _ _ (lin0 K))) a) (x_pow K a))
    have l2 := shP_lift K (negL K c) (shM K v (tl c))
    rw [tl_neg] at l2
    have p2 : PEqN K (shP K (negL K c) (liftP (shM K v (tl c)))) [(K.one, 0 :: v)] :=
      peqN_trans K _ _ _ l2 (lift_congrN K _ _ (mono_inv v (tl c)))
    have p3 : PEq K (mulP K [(K.one, [a])] [(K.one, 0 :: v)]) [(K.one, a :: v)] := fun e => by
      show Found.Mot1.coeff K e (addP [(K.mul K.one K.one, a :: v)] []) = _
      rw [coeff_add, K.one_mul]
      exact DetChain.add_zero' K _
    exact peqN_trans K _ _ _ s1 (peqN_trans K _ _ _ (peqN_mul K _ _ _ _ p1 p2) (peqN_of_peq K _ _ p3))

/-- Shifting by -c undoes shifting by c, up to trailing zero exponents. -/
theorem shP_inv (c : List R) : forall p : Pol R, PEqN K (shP K (negL K c) (shP K c p)) p
  | [] => peqN_refl K _
  | t :: p => by
    have q : shP K (negL K c) (shP K c (t :: p)) =
        addP (shP K (negL K c) (mulP K [(t.1, [])] (shM K t.2 c))) (shP K (negL K c) (shP K c p)) :=
      shP_app K (negL K c) _ _
    rw [q]
    have h : PEq K (mulP K [(t.1, [])] [(K.one, t.2)]) [t] := fun e => by
      show Found.Mot1.coeff K e (addP [(K.mul t.1 K.one, t.2)] []) = Found.Mot1.coeff K e [(t.1, t.2)]
      rw [coeff_add, mul_one' K]
      exact DetChain.add_zero' K _
    have X : PEqN K (shP K (negL K c) (mulP K [(t.1, [])] (shM K t.2 c))) [t] :=
      peqN_trans K _ _ _ (peqN_of_peq K _ _ (shP_mul K _ _ _))
        (peqN_trans K _ _ _ (peqN_mul K _ _ _ _ (peqN_of_peq K _ _ (shP_const K _ t.1)) (mono_inv K t.2 c))
          (peqN_of_peq K _ _ h))
    exact peqN_add K _ _ _ _ X (shP_inv c p)

end

end Found.Mot22

#print axioms Found.Mot22.hd_neg
#print axioms Found.Mot22.tl_neg
#print axioms Found.Mot22.sel_zz
#print axioms Found.Mot22.lin0
#print axioms Found.Mot22.x_pow
#print axioms Found.Mot22.shP_pow
#print axioms Found.Mot22.mono_inv
#print axioms Found.Mot22.shP_inv
