/-
  ym/HaarSOS — T45C-g1 step 1 (strong coupling for every gauge group of T45C): the Haar structure of ym/HaarStr with
  positivity weakened to certified functions.  ym/HaarStr asks I F ≥ 0 for every pointwise non-negative F; the Haar
  integral of a T45C gauge group (stmt/clay/GaugeGrp.HaarOK) gives positivity only on sums of squares modulo the
  ideal of G.  Here a predicate Cert (closed under +, ·, non-negative constants, squares) carries the positivity:
    I_pos        F admissible, Cert F  ⇒  I F ≥ 0
    I_monoC      Cert (F' − F)  ⇒  I F ≤ I F'
    I_bndC       Cert (c0 − F), Cert (c0 + F)  ⇒  −c0 ≤ I F ≤ c0
    ofHaar       every Haar structure of ym/HaarStr is one (Cert = pointwise non-negative)
  The strong-coupling bounds of ym/AreaH and ym/WilsonVol use positivity only for products of link weights and for
  (c ∓ χ)·Πw, which are certified when the factors are; for U in a unitary group N ∓ Re tr U = |U ∓ I|²/2 is a sum
  of squares modulo the ideal.  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.HaarStr
import ym.QuatUnit

namespace HaarSOS

open YMChain Indep Signed

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

structure HaarC (G : Type) (L : Nat) where
  adm : (List G → R) → Prop
  adm_add : ∀ F H, adm F → adm H → adm (fun c => K.add (F c) (H c))
  adm_mul : ∀ F H, adm F → adm H → adm (fun c => K.mul (F c) (H c))
  adm_const : ∀ a : R, adm (fun _ => a)
  adm_neg : ∀ F, adm F → adm (fun c => K.neg (F c))
  Cert : (List G → R) → Prop
  cert_add : ∀ F H, Cert F → Cert H → Cert (fun c => K.add (F c) (H c))
  cert_mul : ∀ F H, Cert F → Cert H → Cert (fun c => K.mul (F c) (H c))
  cert_const : ∀ a : R, O.le K.zero a → Cert (fun _ => a)
  cert_sq : ∀ F : List G → R, Cert (fun c => K.mul (F c) (F c))
  cert_ext : ∀ F H, (∀ c, F c = H c) → Cert F → Cert H
  cert_half : ∀ F, Cert (fun c => K.add (F c) (F c)) → Cert F
  I : (List G → R) → R
  I_add : ∀ F H, adm F → adm H → I (fun c => K.add (F c) (H c)) = K.add (I F) (I H)
  I_smul : ∀ (a : R) F, adm F → I (fun c => K.mul a (F c)) = K.mul a (I F)
  I_one : I (fun _ => K.one) = K.one
  I_pos : ∀ F, adm F → Cert F → O.le K.zero (I F)
  I_ext : ∀ F H, (∀ c, F c = H c) → I F = I H
  indep : ∀ (S T : List Bool) (F H : List G → R), adm F → adm H → S.length = L → T.length = L →
    Factor.disjM S T → depOn S F → depOn T H → I (fun c => K.mul (F c) (H c)) = K.mul (I F) (I H)
  J : Nat → (List G → R) → (List G → R)
  J_adm : ∀ l F, adm F → adm (J l F)
  J_I : ∀ l F, adm F → I (J l F) = I F
  J_mul : ∀ (l : Nat) (T : List Bool) (F H : List G → R), adm F → adm H → Seeds.nthB T l = false → depOn T H →
    ∀ c, J l (fun c' => K.mul (F c') (H c')) c = K.mul (J l F c) (H c)

variable {G : Type} {L : Nat} (H : HaarC K O G L)

theorem I_zero : H.I (fun _ => K.zero) = K.zero := by
  have := H.I_smul K.zero (fun _ => K.one) (H.adm_const K.one)
  rw [DetChain.zero_mul', DetChain.zero_mul'] at this
  exact this

theorem I_neg (F : List G → R) (hF : H.adm F) : H.I (fun c => K.neg (F c)) = K.neg (H.I F) := by
  have e := H.I_add F (fun c => K.neg (F c)) hF (H.adm_neg F hF)
  rw [H.I_ext _ (fun _ => K.zero) (fun c => K.add_neg (F c)), I_zero K O H] at e
  exact uniq_neg K _ _ e.symm

theorem I_const (a : R) : H.I (fun _ => a) = a := by
  have := H.I_smul a (fun _ => K.one) (H.adm_const K.one)
  rw [H.I_one, K.mul_comm a K.one, K.one_mul] at this
  exact this

/-- **Monotonicity on certified differences.** -/
theorem I_monoC (F F' : List G → R) (hF : H.adm F) (hF' : H.adm F')
    (h : H.Cert (fun c => K.add (F' c) (K.neg (F c)))) : O.le (H.I F) (H.I F') := by
  have hd := H.I_pos _ (H.adm_add _ _ hF' (H.adm_neg _ hF)) h
  rw [H.I_add _ _ hF' (H.adm_neg _ hF), I_neg K O H F hF] at hd
  have := O.add_le_add _ _ _ _ hd (O.le_refl (H.I F))
  rw [K.zero_add, K.add_assoc, K.add_comm (K.neg (H.I F)), K.add_neg, DetChain.add_zero'] at this
  exact this

/-- **Two-sided bound from certified bounds.** -/
theorem I_bndC (F : List G → R) (c0 : R) (hF : H.adm F)
    (hlo : H.Cert (fun c => K.add (F c) (K.neg (K.neg c0)))) (hhi : H.Cert (fun c => K.add c0 (K.neg (F c)))) :
    O.le (K.neg c0) (H.I F) ∧ O.le (H.I F) c0 := by
  constructor
  · have := I_monoC K O H (fun _ => K.neg c0) F (H.adm_const _) hF hlo
    rw [I_const K O H] at this; exact this
  · have := I_monoC K O H F (fun _ => c0) hF (H.adm_const _) hhi
    rw [I_const K O H] at this; exact this

theorem zero_le_one : O.le K.zero K.one := by
  have := QuatUnit.sq_nn K O K.one
  rw [K.one_mul] at this; exact this

/-- the product f 0 c · … · f (n−1) c -/
def prodN (f : Nat → List G → R) : Nat → List G → R
  | 0 => fun _ => K.one
  | n + 1 => fun c => K.mul (prodN f n c) (f n c)

/-- **Products of certified functions are certified.** -/
theorem cert_prod (f : Nat → List G → R) (hf : ∀ i, H.Cert (f i)) : ∀ n, H.Cert (prodN K f n)
  | 0 => H.cert_const K.one (zero_le_one K O)
  | n + 1 => H.cert_mul _ _ (cert_prod f hf n) (hf n)

theorem half_nn (a : R) (h : O.le K.zero (K.add a a)) : O.le K.zero a := by
  cases O.le_total K.zero a with
  | inl h0 => exact h0
  | inr h0 =>
    have t := O.add_le_add _ _ _ _ (O.le_refl a) h0
    rw [DetChain.add_zero'] at t
    exact O.le_trans _ _ _ h t

/-- **every Haar structure of ym/HaarStr is a certified one** (Cert = pointwise non-negative) -/
def ofHaar (H0 : HaarStr.Haar K O G L) : HaarC K O G L where
  adm := H0.adm
  adm_add := H0.adm_add
  adm_mul := H0.adm_mul
  adm_const := H0.adm_const
  adm_neg := H0.adm_neg
  Cert := fun F => ∀ c, O.le K.zero (F c)
  cert_add := fun F F' h h' c => by
    have := O.add_le_add _ _ _ _ (h c) (h' c)
    rw [K.zero_add] at this; exact this
  cert_mul := fun F F' h h' c => O.mul_nonneg _ _ (h c) (h' c)
  cert_const := fun _ ha _ => ha
  cert_sq := fun F c => QuatUnit.sq_nn K O (F c)
  cert_ext := fun F F' e h c => by rw [← e c]; exact h c
  cert_half := fun F h c => half_nn K O (F c) (h c)
  I := H0.I
  I_add := H0.I_add
  I_smul := H0.I_smul
  I_one := H0.I_one
  I_pos := H0.I_pos
  I_ext := H0.I_ext
  indep := H0.indep
  J := H0.J
  J_adm := H0.J_adm
  J_I := H0.J_I
  J_mul := H0.J_mul

end HaarSOS

#print axioms HaarSOS.I_zero
#print axioms HaarSOS.I_neg
#print axioms HaarSOS.I_const
#print axioms HaarSOS.I_monoC
#print axioms HaarSOS.I_bndC
#print axioms HaarSOS.zero_le_one
#print axioms HaarSOS.cert_prod
#print axioms HaarSOS.half_nn
#print axioms HaarSOS.ofHaar
