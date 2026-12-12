/-
  ym/HaarStr — T45, cycle 57 (Lad3 step 1, any compact gauge group): an abstract Haar integral over gauge fields.

  SU(2) is a continuous group; Lean core has no Haar measure. The structure below lists exactly the properties of
  the iterated Haar integral over L link variables that the strong-coupling proofs use. It is a hypothesis-carrying
  structure (like ORing), not an axiom: every theorem stated with it holds for every instance. Instances: every finite
  group (normalised counting measure, ym/Indep and ym/MeanZero), and — by Haar's theorem and Fubini for continuous
  functions — every compact group, SU(2) included, on continuous functions (the cited input).

    adm F        F is admissible (closed under +, ·, constants, negation)
    I F          the integral; linear, positive, I 1 = 1
    indep        F depends only on links S, H only on links T, S ∩ T = ∅  ⇒  I(F H) = I F · I H
    J l F        partial integral over link l: admissible, independent of l, I(J l F) = I F,
                 J l (F H) = (J l F) H when H does not depend on l
  Consequences proved here:
    I_mono       F ≤ H pointwise ⇒ I F ≤ I H
    I_bnd        −c ≤ F ≤ c ⇒ −c ≤ I F ≤ c
    single_cover_H   J l f = 0 and H independent of l ⇒ I(f H) = 0

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GapG

namespace HaarStr

open YMChain Indep Signed

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

structure Haar (G : Type) (L : Nat) where
  adm : (List G → R) → Prop
  adm_add : ∀ F H, adm F → adm H → adm (fun c => K.add (F c) (H c))
  adm_mul : ∀ F H, adm F → adm H → adm (fun c => K.mul (F c) (H c))
  adm_const : ∀ a : R, adm (fun _ => a)
  adm_neg : ∀ F, adm F → adm (fun c => K.neg (F c))
  I : (List G → R) → R
  I_add : ∀ F H, adm F → adm H → I (fun c => K.add (F c) (H c)) = K.add (I F) (I H)
  I_smul : ∀ (a : R) F, adm F → I (fun c => K.mul a (F c)) = K.mul a (I F)
  I_one : I (fun _ => K.one) = K.one
  I_pos : ∀ F, adm F → (∀ c, O.le K.zero (F c)) → O.le K.zero (I F)
  I_ext : ∀ F H, (∀ c, F c = H c) → I F = I H
  indep : ∀ (S T : List Bool) (F H : List G → R), adm F → adm H → S.length = L → T.length = L →
    Factor.disjM S T → depOn S F → depOn T H → I (fun c => K.mul (F c) (H c)) = K.mul (I F) (I H)
  J : Nat → (List G → R) → (List G → R)
  J_adm : ∀ l F, adm F → adm (J l F)
  J_I : ∀ l F, adm F → I (J l F) = I F
  J_mul : ∀ (l : Nat) (T : List Bool) (F H : List G → R), adm F → adm H → Seeds.nthB T l = false → depOn T H →
    ∀ c, J l (fun c' => K.mul (F c') (H c')) c = K.mul (J l F c) (H c)

variable {G : Type} {L : Nat} (H : Haar K O G L)

theorem I_zero : H.I (fun _ => K.zero) = K.zero := by
  have := H.I_smul K.zero (fun _ => K.one) (H.adm_const K.one)
  rw [DetChain.zero_mul', DetChain.zero_mul'] at this
  exact this

theorem I_neg (F : List G → R) (hF : H.adm F) : H.I (fun c => K.neg (F c)) = K.neg (H.I F) := by
  have e := H.I_add F (fun c => K.neg (F c)) hF (H.adm_neg F hF)
  rw [H.I_ext _ (fun _ => K.zero) (fun c => K.add_neg (F c)), I_zero K O H] at e
  exact uniq_neg K _ _ e.symm

/-- **Monotonicity.** -/
theorem I_mono (F F' : List G → R) (hF : H.adm F) (hF' : H.adm F') (h : ∀ c, O.le (F c) (F' c)) :
    O.le (H.I F) (H.I F') := by
  have hd := H.I_pos (fun c => K.add (F' c) (K.neg (F c))) (H.adm_add _ _ hF' (H.adm_neg _ hF)) (fun c => by
    have := O.add_le_add _ _ _ _ (h c) (O.le_refl (K.neg (F c)))
    rw [K.add_neg] at this; exact this)
  rw [H.I_add _ _ hF' (H.adm_neg _ hF), I_neg K O H F hF] at hd
  have := O.add_le_add _ _ _ _ hd (O.le_refl (H.I F))
  rw [K.zero_add, K.add_assoc, K.add_comm (K.neg (H.I F)), K.add_neg, DetChain.add_zero'] at this
  exact this

theorem I_const (a : R) : H.I (fun _ => a) = a := by
  have := H.I_smul a (fun _ => K.one) (H.adm_const K.one)
  rw [H.I_one, K.mul_comm a K.one, K.one_mul] at this
  exact this

/-- **Two-sided bound.** -/
theorem I_bnd (F : List G → R) (c0 : R) (hF : H.adm F) (h : ∀ c, O.le (K.neg c0) (F c) ∧ O.le (F c) c0) :
    O.le (K.neg c0) (H.I F) ∧ O.le (H.I F) c0 := by
  constructor
  · have := I_mono K O H (fun _ => K.neg c0) F (H.adm_const _) hF (fun c => (h c).1)
    rw [I_const K O H] at this; exact this
  · have := I_mono K O H F (fun _ => c0) hF (H.adm_const _) (fun c => (h c).2)
    rw [I_const K O H] at this; exact this

/-- **Single-cover rule** for the abstract integral. -/
theorem single_cover_H (l : Nat) (T : List Bool) (f Hf : List G → R) (hf : H.adm f) (hH : H.adm Hf)
    (hT : Seeds.nthB T l = false) (hdep : depOn T Hf) (hz : ∀ c, H.J l f c = K.zero) :
    H.I (fun c => K.mul (f c) (Hf c)) = K.zero := by
  rw [← H.J_I l _ (H.adm_mul _ _ hf hH)]
  rw [H.I_ext _ (fun _ => K.zero) (fun c => by rw [H.J_mul l T f Hf hf hH hT hdep c, hz c, DetChain.zero_mul'])]
  exact I_zero K O H

end HaarStr

#print axioms HaarStr.I_zero
#print axioms HaarStr.I_neg
#print axioms HaarStr.I_mono
#print axioms HaarStr.I_const
#print axioms HaarStr.I_bnd
#print axioms HaarStr.single_cover_H
