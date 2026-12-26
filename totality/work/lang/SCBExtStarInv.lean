/-
  lang/SCBExtStarInv — SC_MAP step S4d on the exterior model (the duality operator is an involution). The operator σ
  on Nat-indexed coefficient vectors (lang/SCBExtStar.starN, e_s ↦ e_(σ s) on the digit part, tail fixed) satisfies
      σ (σ v) = v                                                                                   (starN_inv)
      σ (v + w) = σ v + σ w,   σ (c v) = c (σ v)                                                     (starN_add, starN_smul)
  so σ is a linear automorphism, its own inverse; with Λ = σ L σ (starN_conj) this gives σ Λ σ = L on vectors of the
  form σ w (starN_conj_inv), the operator form of the perfect pairing of lang/SCBExtPD.
    starN_inv, starN_add, starN_smul, starN_conj_inv
  Lean 4 core plus lang/SCBExtStar; proofs by hand, no axioms.
-/
import lang.SCBExtStar

namespace SCBExtStarInv

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat SCBExtStar

section
variable {R : Type} (K : CRing R)

/-- **σ σ = id.** -/
theorem starN_inv (g : Nat) (v : Nat → R) (i : Nat) : starN g (starN g v) i = v i := by
  have hv := sig_valid g (dec g i) (dec_valid g i)
  show starN g v (enc (sig (dec g i)) (tl g i)) = v i
  rw [starN_enc g v (sig (dec g i)) (tl g i) hv, sig_sig (dec g i), enc_dec g i]

/-- σ is additive. -/
theorem starN_add (g : Nat) (v w : Nat → R) (i : Nat) :
    starN g (fun j => K.add (v j) (w j)) i = K.add (starN g v i) (starN g w i) := rfl

/-- σ commutes with scalars. -/
theorem starN_smul (g : Nat) (c : R) (v : Nat → R) (i : Nat) :
    starN g (fun j => K.mul c (v j)) i = K.mul c (starN g v i) := rfl

/-- **σ Λ σ = L** on σ-images: σ (Λ (σ (σ w))) = σ (σ (L (σ (σ w)))) = L (σ σ w). -/
theorem starN_conj_inv (g : Nat) (w : Nat → R) (i : Nat) :
    starN g (ΛN K g w) i = LN K g (starN g w) i := by
  have e : ∀ j, ΛN K g w j = starN g (LN K g (starN g w)) j := fun j => (starN_conj K g w j).symm
  show ΛN K g w (enc (sig (dec g i)) (tl g i)) = LN K g (starN g w) i
  rw [e]
  exact starN_inv g (LN K g (starN g w)) i

end

end SCBExtStarInv

#print axioms SCBExtStarInv.starN_inv
#print axioms SCBExtStarInv.starN_add
#print axioms SCBExtStarInv.starN_smul
#print axioms SCBExtStarInv.starN_conj_inv
