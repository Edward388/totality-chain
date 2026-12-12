/-
  lib/NullCone.lean — T46 shared library: the cone of a null-homotopic map splits (notation of lib/ConeComplex).
  If f = d_B H + H' d_A (on A^(n+1): f a = d_B(H a) + H'(d_A a)), then Φ(a, b) = (a, b + H a) is a chain
  isomorphism from Cone(f) to the direct sum A[1] ⊕ B (differential (a, b) ↦ (−d_A a, d_B b)), with inverse
  Ψ(a, b) = (a, b − H a).
    null_cone_chain   second component of Φ D = second component of D' Φ   (first components agree by definition)
    null_cone_left    Ψ Φ = id
    null_cone_right   Φ Ψ = id
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConeComplex

namespace LibNullCone
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibConeComplex

variable {R : Type} (K : CRing R)

section N
variable (a1 a2 b0 b1 : Nat) (dA dB f H H' : Nat → Nat → R)

/-- Φ(a, b), second component: b + H a. -/
def phiSnd (a b : Nat → R) : Nat → R := vadd K b (mvec (toSemi K) a1 H a)
/-- Ψ(a, b), second component: b − H a. -/
def psiSnd (a b : Nat → R) : Nat → R := vadd K b (vneg K (mvec (toSemi K) a1 H a))

/-- **Φ is a chain map from Cone(f) to A[1] ⊕ B.** -/
theorem null_cone_chain
    (hf : ∀ a i, i < b1 → mvec (toSemi K) a1 f a i
      = K.add (mvec (toSemi K) b0 dB (mvec (toSemi K) a1 H a) i) (mvec (toSemi K) a2 H' (mvec (toSemi K) a1 dA a) i))
    (a b : Nat → R) (i : Nat) (hi : i < b1) :
    phiSnd K a2 H' (coneFst K a1 dA a) (coneSnd K a1 b0 dB f a b) i
      = mvec (toSemi K) b0 dB (phiSnd K a1 H a b) i := by
  show K.add (K.add (mvec (toSemi K) a1 f a i) (mvec (toSemi K) b0 dB b i))
      (mvec (toSemi K) a2 H' (vneg K (mvec (toSemi K) a1 dA a)) i)
    = mvec (toSemi K) b0 dB (vadd K b (mvec (toSemi K) a1 H a)) i
  rw [mvec_neg, mvec_add, hf a i hi]; lib_ring

/-- **Ψ Φ = id.** -/
theorem null_cone_left (a b : Nat → R) (i : Nat) : psiSnd K a1 H a (phiSnd K a1 H a b) i = b i := by
  show K.add (K.add (b i) (mvec (toSemi K) a1 H a i)) (K.neg (mvec (toSemi K) a1 H a i)) = b i
  lib_ring

/-- **Φ Ψ = id.** -/
theorem null_cone_right (a b : Nat → R) (i : Nat) : phiSnd K a1 H a (psiSnd K a1 H a b) i = b i := by
  show K.add (K.add (b i) (K.neg (mvec (toSemi K) a1 H a i))) (mvec (toSemi K) a1 H a i) = b i
  lib_ring

end N
end LibNullCone

#print axioms LibNullCone.null_cone_chain
#print axioms LibNullCone.null_cone_left
#print axioms LibNullCone.null_cone_right
