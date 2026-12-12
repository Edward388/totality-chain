/-
  lib/ConeFunctor.lean — T46 shared library: a commutative square gives a map of cones (notation of lib/ConeComplex).
  Chain maps u : A → A' (u1 on A^(n+1), u2 on A^(n+2)) and v : B → B' (v0 on B^n, v1 on B^(n+1)) with
  f' u1 = v1 f give (a, b) ↦ (u1 a, v0 b), a chain map Cone(f) → Cone(f').
    cone_functor_fst   u2(−d_A a) = −d_A'(u1 a)                    (u2 d_A = d_A' u1)
    cone_functor_snd   v1(f a + d_B b) = f'(u1 a) + d_B'(v0 b)      (v1 d_B = d_B' v0, f' u1 = v1 f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConeComplex

namespace LibConeFunctor
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibConeComplex

variable {R : Type} (K : CRing R)

/-- **First component.** -/
theorem cone_functor_fst (a1 a2 a1' a2' : Nat) (dA dA' u1 u2 : Nat → Nat → R)
    (hu : ∀ a i, i < a2' → mvec (toSemi K) a2 u2 (mvec (toSemi K) a1 dA a) i
      = mvec (toSemi K) a1' dA' (mvec (toSemi K) a1 u1 a) i)
    (a : Nat → R) (i : Nat) (hi : i < a2') :
    mvec (toSemi K) a2 u2 (coneFst K a1 dA a) i = coneFst K a1' dA' (mvec (toSemi K) a1 u1 a) i := by
  show mvec (toSemi K) a2 u2 (vneg K (mvec (toSemi K) a1 dA a)) i
    = K.neg (mvec (toSemi K) a1' dA' (mvec (toSemi K) a1 u1 a) i)
  rw [mvec_neg, hu a i hi]

/-- **Second component.** -/
theorem cone_functor_snd (a1 a1' b0 b1 b0' b1' : Nat) (dB dB' f f' u1 v0 v1 : Nat → Nat → R)
    (hv : ∀ b i, i < b1' → mvec (toSemi K) b1 v1 (mvec (toSemi K) b0 dB b) i
      = mvec (toSemi K) b0' dB' (mvec (toSemi K) b0 v0 b) i)
    (hf : ∀ a i, i < b1' → mvec (toSemi K) b1 v1 (mvec (toSemi K) a1 f a) i
      = mvec (toSemi K) a1' f' (mvec (toSemi K) a1 u1 a) i)
    (a b : Nat → R) (i : Nat) (hi : i < b1') :
    mvec (toSemi K) b1 v1 (coneSnd K a1 b0 dB f a b) i
      = coneSnd K a1' b0' dB' f' (mvec (toSemi K) a1 u1 a) (mvec (toSemi K) b0 v0 b) i := by
  show mvec (toSemi K) b1 v1 (vadd K (mvec (toSemi K) a1 f a) (mvec (toSemi K) b0 dB b)) i
    = K.add (mvec (toSemi K) a1' f' (mvec (toSemi K) a1 u1 a) i) (mvec (toSemi K) b0' dB' (mvec (toSemi K) b0 v0 b) i)
  rw [mvec_add, hf a i hi, hv b i hi]

end LibConeFunctor

#print axioms LibConeFunctor.cone_functor_fst
#print axioms LibConeFunctor.cone_functor_snd
