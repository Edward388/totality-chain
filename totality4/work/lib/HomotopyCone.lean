/-
  lib/HomotopyCone.lean — T46 shared library: homotopic maps have isomorphic cones (notation of lib/ConeComplex,
  lib/NullCone). If f a = g a + d_B(H a) + H'(d_A a) on A^(n+1), then Φ(a, b) = (a, b + H a) is a chain map
  Cone(f) → Cone(g), with inverse Ψ(a, b) = (a, b − H a) (lib/NullCone null_cone_left/right).
    htpy_cone_chain   second component of Φ D_f = second component of D_g Φ (first components agree by definition)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NullCone

namespace LibHomotopyCone
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibConeComplex LibNullCone

variable {R : Type} (K : CRing R)

/-- **Φ is a chain map Cone(f) → Cone(g).** -/
theorem htpy_cone_chain (a1 a2 b0 b1 : Nat) (dA dB f g H H' : Nat → Nat → R)
    (hf : ∀ a i, i < b1 → mvec (toSemi K) a1 f a i
      = K.add (mvec (toSemi K) a1 g a i)
          (K.add (mvec (toSemi K) b0 dB (mvec (toSemi K) a1 H a) i) (mvec (toSemi K) a2 H' (mvec (toSemi K) a1 dA a) i)))
    (a b : Nat → R) (i : Nat) (hi : i < b1) :
    phiSnd K a2 H' (coneFst K a1 dA a) (coneSnd K a1 b0 dB f a b) i
      = coneSnd K a1 b0 dB g a (phiSnd K a1 H a b) i := by
  show K.add (K.add (mvec (toSemi K) a1 f a i) (mvec (toSemi K) b0 dB b i))
      (mvec (toSemi K) a2 H' (vneg K (mvec (toSemi K) a1 dA a)) i)
    = K.add (mvec (toSemi K) a1 g a i) (mvec (toSemi K) b0 dB (vadd K b (mvec (toSemi K) a1 H a)) i)
  rw [mvec_neg, mvec_add, hf a i hi]; lib_ring

end LibHomotopyCone

#print axioms LibHomotopyCone.htpy_cone_chain
