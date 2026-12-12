/-
  T333 piece Mot20. found/Mot20 -- the shift to the origin respects equality up to trailing zero
  exponents (definition ladder toward intersection numbers, the standard conjectures and motives).

  Normalising a lifted polynomial is lifting with cz 0 after normalising (normP_lift), so lifting
  respects PEqN (lift_congrN). The shifted monomial of m and of its normal form agree up to PEqN
  (shM_nrm: a trailing zero exponent contributes the factor 1 lifted, which normalises to 1),
  hence shP c p and shP c (normP p) agree (shP_normP), and the shift respects PEqN (shP_congrN).
    * liftZ;
    * normP_lift, lift_congrN, const_nrm, shM_nrm, shP_normP, shP_congrN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot19

namespace Found.Mot20

open DetChain (CRing)
open Found.Mot1 (Mon Pol PEq addP mulP)
open Found.Mot13 (onePol)
open Found.Mot14 (linP_peq)
open Found.Mot17 (liftP powP shM shP linX hd0 tl)
open Found.Mot18 (coeff_map one_l shP_congr)
open Found.Mot19 (cz nrm normP PEqN cz_cases peqN_refl peqN_symm peqN_trans peqN_of_peq peqN_mul peqN_add)

section
variable {R : Type} (K : CRing R)

def liftZ (S : Pol R) : Pol R := S.map (fun t => (t.1, cz 0 t.2))

theorem normP_lift : forall S : Pol R, normP (liftP S) = liftZ (normP S)
  | [] => rfl
  | _ :: S => congrArg (List.cons _) (normP_lift S)

theorem lift_congrN (S S' : Pol R) (h : PEqN K S S') : PEqN K (liftP S) (liftP S') := by
  show PEq K (normP (liftP S)) (normP (liftP S'))
  rw [normP_lift, normP_lift]
  exact fun e => (coeff_map K (cz 0) e (normP S)).trans
    ((linP_peq K _ (normP S) (normP S') h).trans (coeff_map K (cz 0) e (normP S')).symm)

theorem const_nrm (c : R) : PEqN K [(c, [0])] [(c, [])] := fun _ => rfl

theorem shM_nrm : forall (m : Mon) (cs : List R), PEqN K (shM K m cs) (shM K (nrm m) cs)
  | [], _ => peqN_refl K _
  | a :: v, cs => by
    show PEqN K (mulP K (powP K (linX K (hd0 K cs)) a) (liftP (shM K v (tl cs)))) (shM K (cz a (nrm v)) cs)
    have ih := shM_nrm v (tl cs)
    cases cz_cases a (nrm v) with
    | inl h =>
      have ⟨ha, hv, hc⟩ := h
      rw [hc]
      subst ha
      rw [hv] at ih
      show PEqN K (mulP K (onePol K) (liftP (shM K v (tl cs)))) [(K.one, [])]
      exact peqN_trans K _ _ _ (peqN_of_peq K _ _ (one_l K _))
        (peqN_trans K _ _ _ (lift_congrN K _ _ ih) (const_nrm K K.one))
    | inr h =>
      rw [h]
      exact peqN_mul K _ _ _ _ (peqN_refl K _) (lift_congrN K _ _ ih)

theorem shP_normP (cs : List R) : forall p : Pol R, PEqN K (shP K cs p) (shP K cs (normP p))
  | [] => peqN_refl K _
  | t :: p => by
    show PEqN K (addP (mulP K [(t.1, [])] (shM K t.2 cs)) (shP K cs p))
      (addP (mulP K [(t.1, [])] (shM K (nrm t.2) cs)) (shP K cs (normP p)))
    exact peqN_add K _ _ _ _ (peqN_mul K _ _ _ _ (peqN_refl K _) (shM_nrm K t.2 cs)) (shP_normP cs p)

theorem shP_congrN (cs : List R) (p q : Pol R) (h : PEqN K p q) : PEqN K (shP K cs p) (shP K cs q) :=
  peqN_trans K _ _ _ (shP_normP K cs p)
    (peqN_trans K _ _ _ (peqN_of_peq K _ _ (shP_congr K cs _ _ h)) (peqN_symm K _ _ (shP_normP K cs q)))

end

end Found.Mot20

#print axioms Found.Mot20.normP_lift
#print axioms Found.Mot20.lift_congrN
#print axioms Found.Mot20.const_nrm
#print axioms Found.Mot20.shM_nrm
#print axioms Found.Mot20.shP_normP
#print axioms Found.Mot20.shP_congrN
