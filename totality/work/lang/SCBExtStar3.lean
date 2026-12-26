/-
  lang/SCBExtStar3 — SC_MAP step S11-B6 (Lieberman route, the operator σ): on Nat-indexed vectors (lang/SCBExtStar)
  the Hodge-star type operator σ = starN is a linear involution that reverses the grading:
      σ (σ v) = v                                                           (starN_inv)
      σ (a + b) = σ a + σ b,  σ (c b) = c σ b                               (starN_add, starN_smul)
      v homogeneous of weight e, e + e' = 2g  ⇒  σ v homogeneous of weight e'      (starN_hom)
  so with Λ = σ L σ (starN_conj) the remaining input for B on abelian varieties is that σ is induced by an
  algebraic correspondence (the Fourier transform of the Poincaré bundle up to sign).
    add_cancel, starN_inv, starN_add, starN_smul, starN_hom
  Lean 4 core plus lang/SCBExtStar2; proofs by hand (lib_nat), no axioms.
-/
import lang.SCBExtStar2

namespace SCBExtStar3

open DetChain LibRing SCBStringR SCBExtSl2 SCBExtEnc SCBExtNat SCBExtStar SCBExtStar2

theorem add_cancel (a b : Nat) : ∀ c, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_cancel a b c (Nat.succ.inj h)

section
variable {R : Type} (K : CRing R)

/-- **σ is an involution.** -/
theorem starN_inv (g : Nat) (v : Nat → R) (i : Nat) : starN g (starN g v) i = v i := by
  have hv := sig_valid g (dec g i) (dec_valid g i)
  show starN g v (enc (sig (dec g i)) (tl g i)) = v i
  rw [starN_enc g v (sig (dec g i)) (tl g i) hv, sig_sig (dec g i), enc_dec g i]

theorem starN_add (g : Nat) (a b : Nat → R) (i : Nat) :
    starN g (fun j => K.add (a j) (b j)) i = K.add (starN g a i) (starN g b i) := rfl

theorem starN_smul (g : Nat) (c : R) (b : Nat → R) (i : Nat) :
    starN g (fun j => K.mul c (b j)) i = K.mul c (starN g b i) := rfl

/-- **σ maps weight e to weight 2g − e.** -/
theorem starN_hom (g e e' : Nat) (he : e + e' = g + g) (v : Nat → R) (hv : HomR K (wtN g) e v) :
    HomR K (wtN g) e' (starN g v) := fun i hi => by
  show v (enc (sig (dec g i)) (tl g i)) = K.zero
  refine hv _ (fun h => hi ?_)
  have hs := wt_star g i
  rw [h] at hs
  have e1 : wtN g i + e = e' + e := by
    have a1 : wtN g i + e = e + wtN g i := by lib_nat
    have a2 : e' + e = e + e' := by lib_nat
    rw [a1, a2, hs, he]
  exact add_cancel (wtN g i) e' e e1

end

end SCBExtStar3

#print axioms SCBExtStar3.add_cancel
#print axioms SCBExtStar3.starN_inv
#print axioms SCBExtStar3.starN_add
#print axioms SCBExtStar3.starN_smul
#print axioms SCBExtStar3.starN_hom
