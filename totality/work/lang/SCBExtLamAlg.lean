/-
  lang/SCBExtLamAlg — SC_MAP step S11-B6 on the exterior model (algebraicity of Λ from σ and L). For any class Alg of
  operators on Nat-indexed coefficient vectors that is closed under composition and under pointwise equality, if the
  Lefschetz operator L (lang/SCBExtNat.LN) and the duality operator σ (lang/SCBExtStar.starN) belong to Alg, so does
  the dual Lefschetz operator Λ:
      Λ = σ L σ   (lang/SCBExtStar.starN_conj)   ⇒   L, σ ∈ Alg  ⇒  Λ ∈ Alg                      (lam_alg)
  This is a conditional statement (σ algebraic is a hypothesis) and does not close step B6: σ is not expected to be
  algebraic on a general abelian variety. The main route for B6 is the Fourier operator F (lang/SCBExtFour, Λ = F L F),
  whose algebraicity (Chern character of the Poincaré bundle) remains to be proved.
    lam_alg
  Lean 4 core plus lang/SCBExtStarInv; no axioms.
-/
import lang.SCBExtStarInv

namespace SCBExtLamAlg

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat SCBExtStar

section
variable {R : Type} (K : CRing R)

/-- **L, σ algebraic ⇒ Λ algebraic.** -/
theorem lam_alg (g : Nat) (Alg : ((Nat → R) → (Nat → R)) → Prop)
    (hext : ∀ A B : (Nat → R) → (Nat → R), (∀ v i, A v i = B v i) → Alg A → Alg B)
    (hcomp : ∀ A B : (Nat → R) → (Nat → R), Alg A → Alg B → Alg (fun v => A (B v)))
    (hL : Alg (LN K g)) (hs : Alg (starN g)) : Alg (ΛN K g) :=
  hext (fun v => starN g (LN K g (starN g v))) (ΛN K g) (fun v i => starN_conj K g v i)
    (hcomp (starN g) (fun v => LN K g (starN g v)) hs (hcomp (LN K g) (starN g) hL hs))

end

end SCBExtLamAlg

#print axioms SCBExtLamAlg.lam_alg
