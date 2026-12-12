/-
  T333 piece Mot19. found/Mot19 -- equality of polynomials up to trailing zero exponents
  (definition ladder toward intersection numbers, the standard conjectures and motives).

  An exponent vector is a list of naturals, so x_0^0 can be written [] or [0]; the shift of Mot17
  produces both. nrm strips trailing zeros (cz puts a back in front unless the result would be a
  lone zero). nrm is idempotent (nrm_nrm), commutes with cz (nrm_cz), and the sum of exponent
  vectors only depends on their normal forms (nrm_addV). normP normalises every exponent of a
  polynomial; PEqN p q says normP p and normP q have equal coefficients. PEqN is an equivalence
  (peqN_refl/symm/trans), follows from PEq (peqN_of_peq), and products and sums respect it
  (normP_mul: normP (p q) = normP (normP p normP q) on the nose; peqN_mul, peqN_add).
    * cz, nrm, normP, PEqN;
    * nrm_cz, nrm_nrm, addV_nil_r, cz_zero_nil, nrm_addV, normP_app, normP_mulT, normP_mul,
      normP_congr, peqN_refl, peqN_symm, peqN_trans, peqN_of_peq, peqN_mul, peqN_add.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot18

namespace Found.Mot19

open DetChain (CRing)
open Found.Mot1 (Mon Pol coeff PEq addP addV mulT mulP coeff_add peq_trans peq_symm peq_refl)
open Found.Mot14 (linP_peq mul_congr_l mul_congr_r)
open Found.Mot18 (coeff_map)

/-- a in front of w, unless that is a lone trailing zero. -/
def cz : Nat -> Mon -> Mon
  | 0, [] => []
  | 0, b :: w => 0 :: b :: w
  | a + 1, w => (a + 1) :: w

/-- Strip trailing zeros. -/
def nrm : Mon -> Mon
  | [] => []
  | a :: v => cz a (nrm v)

theorem nrm_cz : forall (a : Nat) (w : Mon), nrm (cz a w) = cz a (nrm w)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, _ => rfl

theorem nrm_nrm : forall v : Mon, nrm (nrm v) = nrm v
  | [] => rfl
  | a :: v => by
    show nrm (cz a (nrm v)) = cz a (nrm v)
    rw [nrm_cz, nrm_nrm v]

theorem addV_nil_r : forall u : Mon, addV u [] = u
  | [] => rfl
  | _ :: _ => rfl

/-- cz with a nonempty tail or a nonzero head is a cons. -/
theorem cz_cases : forall (a : Nat) (w : Mon), (a = 0 /\ w = [] /\ cz a w = []) \/ cz a w = a :: w
  | 0, [] => Or.inl (And.intro rfl (And.intro rfl rfl))
  | 0, _ :: _ => Or.inr rfl
  | _ + 1, _ => Or.inr rfl

theorem nrm_addV : forall u v : Mon, nrm (addV u v) = nrm (addV (nrm u) (nrm v))
  | [], v => by
    show nrm v = nrm (nrm v)
    rw [nrm_nrm]
  | a :: u, [] => by
    show nrm (a :: u) = nrm (addV (nrm (a :: u)) [])
    rw [addV_nil_r, nrm_nrm]
  | a :: u, b :: v => by
    show cz (a + b) (nrm (addV u v)) = nrm (addV (cz a (nrm u)) (cz b (nrm v)))
    rw [nrm_addV u v]
    cases cz_cases a (nrm u) with
    | inl h =>
      have ⟨ha, hu, hc⟩ := h
      rw [hc, ha, hu, Nat.zero_add]
      show cz b (nrm (nrm v)) = nrm (cz b (nrm v))
      rw [nrm_cz, nrm_nrm]
    | inr h =>
      rw [h]
      cases cz_cases b (nrm v) with
      | inl h' =>
        have ⟨hb, hv, hc'⟩ := h'
        rw [hc', hb, hv, Nat.add_zero, addV_nil_r, addV_nil_r]
        show cz a (nrm (nrm u)) = cz a (nrm (nrm u))
        rfl
      | inr h' =>
        rw [h']
        show cz (a + b) (nrm (addV (nrm u) (nrm v))) = cz (a + b) (nrm (addV (nrm u) (nrm v)))
        rfl

section
variable {R : Type} (K : CRing R)

def normP (p : Pol R) : Pol R := p.map (fun t => (t.1, nrm t.2))

/-- Equal coefficients after normalising the exponents. -/
def PEqN (p q : Pol R) : Prop := PEq K (normP p) (normP q)

theorem normP_app : forall A B : Pol R, normP (A ++ B) = normP A ++ normP B
  | [], _ => rfl
  | _ :: A, B => congrArg (List.cons _) (normP_app A B)

theorem normP_mulT (t : R × Mon) : forall q : Pol R,
    normP (mulT K t q) = normP (mulT K (t.1, nrm t.2) (normP q))
  | [] => rfl
  | s :: q => by
    show (K.mul t.1 s.1, nrm (addV t.2 s.2)) :: normP (mulT K t q) =
      (K.mul t.1 s.1, nrm (addV (nrm t.2) (nrm s.2))) :: normP (mulT K (t.1, nrm t.2) (normP q))
    rw [nrm_addV, normP_mulT t q]

theorem normP_mul (q : Pol R) : forall p : Pol R, normP (mulP K p q) = normP (mulP K (normP p) (normP q))
  | [] => rfl
  | t :: p => by
    show normP (mulT K t q ++ mulP K p q) = normP (mulT K (t.1, nrm t.2) (normP q) ++ mulP K (normP p) (normP q))
    rw [normP_app, normP_app, normP_mulT, normP_mul q p]

theorem normP_congr (p q : Pol R) (h : PEq K p q) : PEq K (normP p) (normP q) := fun e =>
  (coeff_map K nrm e p).trans ((linP_peq K _ p q h).trans (coeff_map K nrm e q).symm)

theorem peqN_refl (p : Pol R) : PEqN K p p := peq_refl K _
theorem peqN_symm (p q : Pol R) (h : PEqN K p q) : PEqN K q p := peq_symm K _ _ h
theorem peqN_trans (p q r : Pol R) (h1 : PEqN K p q) (h2 : PEqN K q r) : PEqN K p r := peq_trans K _ _ _ h1 h2

theorem peqN_of_peq (p q : Pol R) (h : PEq K p q) : PEqN K p q := normP_congr K p q h

theorem peqN_mul (p p' q q' : Pol R) (hp : PEqN K p p') (hq : PEqN K q q') : PEqN K (mulP K p q) (mulP K p' q') := by
  show PEq K (normP (mulP K p q)) (normP (mulP K p' q'))
  rw [normP_mul K q p, normP_mul K q' p']
  exact normP_congr K _ _ (peq_trans K _ _ _ (mul_congr_l K _ _ _ hp) (mul_congr_r K _ _ _ hq))

theorem peqN_add (p p' q q' : Pol R) (hp : PEqN K p p') (hq : PEqN K q q') : PEqN K (addP p q) (addP p' q') := by
  intro e
  show coeff K e (normP (p ++ q)) = coeff K e (normP (p' ++ q'))
  rw [normP_app, normP_app]
  show coeff K e (addP (normP p) (normP q)) = coeff K e (addP (normP p') (normP q'))
  rw [coeff_add, coeff_add, hp e, hq e]

end

end Found.Mot19

#print axioms Found.Mot19.nrm_cz
#print axioms Found.Mot19.nrm_nrm
#print axioms Found.Mot19.addV_nil_r
#print axioms Found.Mot19.cz_cases
#print axioms Found.Mot19.nrm_addV
#print axioms Found.Mot19.normP_app
#print axioms Found.Mot19.normP_mulT
#print axioms Found.Mot19.normP_mul
#print axioms Found.Mot19.normP_congr
#print axioms Found.Mot19.peqN_refl
#print axioms Found.Mot19.peqN_symm
#print axioms Found.Mot19.peqN_trans
#print axioms Found.Mot19.peqN_of_peq
#print axioms Found.Mot19.peqN_mul
#print axioms Found.Mot19.peqN_add
