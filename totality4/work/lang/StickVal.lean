/-
  lang/StickVal — T54, cycle 828 (step 2): **the P_t-order of J is exactly one** (when P_t | J), in computational form.
  R ∋ J, J', with J·J' = p (JacNormN.jac_norm); ι₂ : R → A a ring map (A = ℤ/p², ζ ↦ the Teichmüller root), red : A → 𝔽_p
  the reduction, ι = red ∘ ι₂ (the map to R/P_t):
    val_one   ι(J) = 0 and p ≠ 0 in A  ⇒  red(ι₂ J) = 0 and ι₂ J ≠ 0     (J ∈ P_t, J ∉ P_t²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.HasseCM

namespace StickVal

variable {R A F : Type} (T : DetChain.CRing R) (Ar : DetChain.CRing A) (K : DetChain.CRing F)

/-- **J ∈ P_t, J ∉ P_t²**: if J J' = p, ι₂ is multiplicative, ι₂(p) ≠ 0 in A, and red(ι₂ J) = ι(J) = 0. -/
theorem val_one (ι₂ : R → A) (red : A → F) (hmul : ∀ a b, ι₂ (T.mul a b) = Ar.mul (ι₂ a) (ι₂ b))
    (hz : ∀ b, Ar.mul Ar.zero b = Ar.zero) (J J' P : R) (hJ : T.mul J J' = P) (hP : ι₂ P ≠ Ar.zero)
    (hdiv : red (ι₂ J) = K.zero) : red (ι₂ J) = K.zero ∧ ι₂ J ≠ Ar.zero :=
  ⟨hdiv, fun h0 => hP (by rw [← hJ, hmul, h0, hz])⟩

/-- **p ≠ 0 in ℤ/p²** (any q + 1 below the modulus is nonzero): ZMod.nsm_one_val, md_small. -/
theorem small_ne_zero (M q : Nat) (hq : q + 1 < M + 1) :
    Frobenius.nsm (ZMod.ring M) (q + 1) (ZMod.ring M).one ≠ (ZMod.ring M).zero := fun h => by
  have h1 := congrArg Subtype.val h
  rw [ZMod.nsm_one_val, ZMod.md_small M _ hq] at h1
  have h2 : q + 1 = 0 := h1
  nomatch h2

end StickVal

#print axioms StickVal.val_one
#print axioms StickVal.small_ne_zero
