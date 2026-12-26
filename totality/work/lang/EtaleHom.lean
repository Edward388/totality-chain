/-
  lang/EtaleHom — LGL Shimura step, piece E1 (étale certificates are transported by ring maps compatible with the
  derivation). If σ : P → Q is a ring map (σ(a + b) = σ a + σ b, σ(a b) = σ a σ b, σ 1 = 1) and D_Q ∘ σ = σ ∘ D_P,
  then a certificate a f + b D f = 1 maps to σ a · σ f + σ b · D(σ f) = 1:
      Etale D_P f  ⇒  Etale D_Q (σ f)                                            (etale_hom)
  e.g. the translation x ↦ x + c and the scaling x ↦ u x (u a unit, D u = 0) of polynomial rings, or base change of
  coefficients (lang/StdEtaleBC is the polynomial case): étaleness is a property of the map, not of the coordinate.
    etale_hom, etale_iso
  Lean 4 core plus lang/EtaleAlg; proofs by hand, no axioms.
-/
import lang.EtaleAlg

namespace EtaleHom

open DetChain LibRing EtaleAlg

/-- **a ring map commuting with the derivations carries étale elements to étale elements.** -/
theorem etale_hom {P Q : Type} (KP : CRing P) (KQ : CRing Q) (DP : P → P) (DQ : Q → Q) (σ : P → Q)
    (hadd : ∀ a b, σ (KP.add a b) = KQ.add (σ a) (σ b)) (hmul : ∀ a b, σ (KP.mul a b) = KQ.mul (σ a) (σ b))
    (hone : σ KP.one = KQ.one) (hD : ∀ a, DQ (σ a) = σ (DP a)) (f : P) (h : Etale KP DP f) : Etale KQ DQ (σ f) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨σ a, σ b, ?_⟩
  rw [hD f, ← hmul a f, ← hmul b (DP f), ← hadd, hab, hone]

/-- **étaleness is invariant under isomorphisms commuting with the derivation.** -/
theorem etale_iso {P Q : Type} (KP : CRing P) (KQ : CRing Q) (DP : P → P) (DQ : Q → Q) (σ : P → Q) (τ : Q → P)
    (hadd : ∀ a b, σ (KP.add a b) = KQ.add (σ a) (σ b)) (hmul : ∀ a b, σ (KP.mul a b) = KQ.mul (σ a) (σ b))
    (hone : σ KP.one = KQ.one) (hD : ∀ a, DQ (σ a) = σ (DP a))
    (tadd : ∀ a b, τ (KQ.add a b) = KP.add (τ a) (τ b)) (tmul : ∀ a b, τ (KQ.mul a b) = KP.mul (τ a) (τ b))
    (tone : τ KQ.one = KP.one) (tD : ∀ a, DP (τ a) = τ (DQ a)) (hτσ : ∀ a, τ (σ a) = a) (f : P) :
    (Etale KP DP f → Etale KQ DQ (σ f)) ∧ (Etale KQ DQ (σ f) → Etale KP DP f) := by
  refine ⟨etale_hom KP KQ DP DQ σ hadd hmul hone hD f, fun h => ?_⟩
  have h2 := etale_hom KQ KP DQ DP τ tadd tmul tone tD (σ f) h
  rw [hτσ f] at h2
  exact h2

end EtaleHom

#print axioms EtaleHom.etale_hom
#print axioms EtaleHom.etale_iso
