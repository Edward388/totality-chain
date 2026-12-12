/-
  ym/HaarE — T45C-g1 step 9: a code-indexed certified Haar structure.  ym/HaarSOS.HaarC integrates arbitrary
  functions List G → R; the Haar integral h of a T45C gauge group (stmt/clay/GaugeGrp.HaarOK) is defined on
  polynomials, and a polynomial cannot be read back from its function without choice.  Here the observables are
  codes (an arbitrary type A with sum, product, constants, negation) with an evaluation ev : A → (List G → R) that is
  a ring map; the integral, the certificates and independence live on codes (the chain uses no partial integrals).
    HaarE          the structure
    ofC            every certified Haar structure on functions is one (codes = functions, ev = application)
    I_zero, I_neg, I_const, I_monoE, I_bndE   the basic laws, as in ym/HaarSOS
  The polynomial model (codes = rational polynomials in the link coordinates, I = product of h over the links,
  certificates = sums of squares modulo the ideal of G) is the next step.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.HaarSOS

namespace HaarE

open YMChain Indep Signed HaarSOS

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

structure HaarE (G : Type) (L : Nat) where
  A : Type
  ev : A → List G → R
  add : A → A → A
  mul : A → A → A
  const : R → A
  neg : A → A
  ev_add : ∀ F H c, ev (add F H) c = K.add (ev F c) (ev H c)
  ev_mul : ∀ F H c, ev (mul F H) c = K.mul (ev F c) (ev H c)
  ev_const : ∀ a c, ev (const a) c = a
  ev_neg : ∀ F c, ev (neg F) c = K.neg (ev F c)
  Cert : A → Prop
  cert_add : ∀ F H, Cert F → Cert H → Cert (add F H)
  cert_mul : ∀ F H, Cert F → Cert H → Cert (mul F H)
  cert_const : ∀ a : R, O.le K.zero a → Cert (const a)
  cert_sq : ∀ F, Cert (mul F F)
  cert_ext : ∀ F H, (∀ c, ev F c = ev H c) → Cert F → Cert H
  cert_half : ∀ F, Cert (add F F) → Cert F
  I : A → R
  I_add : ∀ F H, I (add F H) = K.add (I F) (I H)
  I_smul : ∀ (a : R) F, I (mul (const a) F) = K.mul a (I F)
  I_one : I (const K.one) = K.one
  I_pos : ∀ F, Cert F → O.le K.zero (I F)
  I_ext : ∀ F H, (∀ c, ev F c = ev H c) → I F = I H
  indep : ∀ (S T : List Bool) (F H : A), S.length = L → T.length = L →
    Factor.disjM S T → depOn S (ev F) → depOn T (ev H) → I (mul F H) = K.mul (I F) (I H)

variable {G : Type} {L : Nat} (H : HaarE K O G L)

/-- rewrite the evaluation of a code built from add, mul, neg, const into ring operations -/
macro "ev_norm" : tactic => `(tactic| repeat (first | rw [HaarE.HaarE.ev_add] | rw [HaarE.HaarE.ev_mul] | rw [HaarE.HaarE.ev_neg] | rw [HaarE.HaarE.ev_const]))

theorem I_zero : H.I (H.const K.zero) = K.zero := by
  have e := H.I_smul K.zero (H.const K.one)
  rw [H.I_ext (H.mul (H.const K.zero) (H.const K.one)) (H.const K.zero) (fun c => by
    rw [H.ev_mul, H.ev_const, H.ev_const, DetChain.zero_mul']), DetChain.zero_mul'] at e
  exact e

theorem I_neg (F : H.A) : H.I (H.neg F) = K.neg (H.I F) := by
  have e := H.I_add F (H.neg F)
  rw [H.I_ext (H.add F (H.neg F)) (H.const K.zero) (fun c => by
    rw [H.ev_add, H.ev_neg, H.ev_const, K.add_neg]), I_zero K O H] at e
  exact uniq_neg K _ _ e.symm

theorem I_const (a : R) : H.I (H.const a) = a := by
  have e := H.I_smul a (H.const K.one)
  rw [H.I_one, H.I_ext (H.mul (H.const a) (H.const K.one)) (H.const a) (fun c => by
    rw [H.ev_mul, H.ev_const, H.ev_const, K.mul_comm, K.one_mul]), K.mul_comm, K.one_mul] at e
  exact e

/-- monotonicity on certified differences -/
theorem I_monoE (F F' : H.A) (h : H.Cert (H.add F' (H.neg F))) : O.le (H.I F) (H.I F') := by
  have p := H.I_pos _ h
  rw [H.I_add, I_neg K O H] at p
  have s := O.add_le_add _ _ _ _ p (O.le_refl (H.I F))
  rw [K.zero_add, K.add_assoc, K.add_comm (K.neg (H.I F)), K.add_neg, DetChain.add_zero'] at s
  exact s

/-- certified bounds −c0 ≤ F ≤ c0 give −c0 ≤ I F ≤ c0 -/
theorem I_bndE (F : H.A) (c0 : R) (h1 : H.Cert (H.add (H.const c0) (H.neg F)))
    (h2 : H.Cert (H.add (H.const c0) F)) : O.le (K.neg c0) (H.I F) ∧ O.le (H.I F) c0 := by
  constructor
  · have p := H.I_pos _ h2
    rw [H.I_add, I_const K O H] at p
    have s := O.add_le_add _ _ _ _ p (O.le_refl (K.neg c0))
    rw [K.zero_add, K.add_comm c0, K.add_assoc, K.add_neg, DetChain.add_zero'] at s
    exact s
  · have := I_monoE K O H F (H.const c0) h1
    rw [I_const K O H] at this
    exact this

/-- **every certified Haar structure on functions is a code-indexed one** (codes = admissible functions) -/
def ofC (H0 : HaarC K O G L) : HaarE K O G L where
  A := { F : List G → R // H0.adm F }
  ev := fun F => F.1
  add := fun F F' => ⟨fun c => K.add (F.1 c) (F'.1 c), H0.adm_add _ _ F.2 F'.2⟩
  mul := fun F F' => ⟨fun c => K.mul (F.1 c) (F'.1 c), H0.adm_mul _ _ F.2 F'.2⟩
  const := fun a => ⟨fun _ => a, H0.adm_const a⟩
  neg := fun F => ⟨fun c => K.neg (F.1 c), H0.adm_neg _ F.2⟩
  ev_add := fun _ _ _ => rfl
  ev_mul := fun _ _ _ => rfl
  ev_const := fun _ _ => rfl
  ev_neg := fun _ _ => rfl
  Cert := fun F => H0.Cert F.1
  cert_add := fun F F' h h' => H0.cert_add _ _ h h'
  cert_mul := fun F F' h h' => H0.cert_mul _ _ h h'
  cert_const := fun a ha => H0.cert_const a ha
  cert_sq := fun F => H0.cert_sq F.1
  cert_ext := fun F F' e h => H0.cert_ext _ _ e h
  cert_half := fun F h => H0.cert_half _ h
  I := fun F => H0.I F.1
  I_add := fun F F' => H0.I_add _ _ F.2 F'.2
  I_smul := fun a F => H0.I_smul a _ F.2
  I_one := H0.I_one
  I_pos := fun F h => H0.I_pos _ F.2 h
  I_ext := fun F F' e => H0.I_ext _ _ e
  indep := fun S T F F' hS hT hd hF hF' => H0.indep S T _ _ F.2 F'.2 hS hT hd hF hF'

end HaarE

#print axioms HaarE.I_zero
#print axioms HaarE.I_neg
#print axioms HaarE.I_const
#print axioms HaarE.I_monoE
#print axioms HaarE.I_bndE
#print axioms HaarE.ofC
