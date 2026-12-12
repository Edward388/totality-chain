/-
  lib/AcyclicCone.lean — T46 shared library: the cone of a quasi-isomorphism is acyclic (one degree at a time;
  notation of lib/ConeComplex, lib/ConeCocycle, lib/ConeExactH). If H(f) is injective on H^(n+1) and surjective
  on H^n (stated on cocycles), every cone cocycle (a, b), a ∈ A^(n+1), b ∈ B^n, is a cone coboundary D(x, y).
    acyclic_cone   (a, b) cocycle ⇒ ∃ x y, (a, b) = D(x, y)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConeCocycle
import lib.ConeExactH

namespace LibAcyclicCone
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibConeComplex LibConeCocycle LibConeExactH

variable {R : Type} (K : CRing R)

/-- **Cone of a quasi-isomorphism: every cocycle is a coboundary.** -/
theorem acyclic_cone (n0 a1 a2 bm b0 b1 : Nat) (dA0 dA dBm dB f0 f : Nat → Nat → R)
    (hsq : ∀ x i, i < b1 → mvec (toSemi K) b0 dB (mvec (toSemi K) n0 f0 x) i
      = mvec (toSemi K) a1 f (mvec (toSemi K) n0 dA0 x) i)
    (inj : ∀ a, Ker K a2 a1 dA a → Img K b1 b0 dB (mvec (toSemi K) a1 f a) → Img K a1 n0 dA0 a)
    (surj : ∀ b', Ker K b1 b0 dB b' → ∃ x y, Ker K a1 n0 dA0 x
      ∧ VEq b0 (vadd K (mvec (toSemi K) n0 f0 x) (mvec (toSemi K) bm dBm y)) b')
    (a b : Nat → R) (hA : VEq a2 (coneFst K a1 dA a) (vzero K))
    (hab : VEq b1 (coneSnd K a1 b0 dB f a b) (vzero K)) :
    ∃ x y, VEq a1 (coneFst K n0 dA0 x) a ∧ VEq b0 (coneSnd K n0 bm dBm f0 x y) b := by
  obtain ⟨a0, ha0⟩ := inj a (cone_cocyc_fst K a1 a2 dA a hA) (cone_cocyc_snd K a1 b0 b1 dB f a b hab)
  have hb' := cone_exactH_cocyc K n0 a1 b0 b1 dA0 dB f0 f hsq a a0 b ha0 hab
  obtain ⟨x1, y1, hx1, hy1⟩ := surj _ hb'
  refine ⟨vadd K x1 (vneg K a0), y1, fun i hi => ?_, fun i hi => ?_⟩
  · show K.neg (mvec (toSemi K) n0 dA0 (vadd K x1 (vneg K a0)) i) = a i
    rw [mvec_add, mvec_neg, hx1 i hi, ha0 i hi]; lib_ring
  · have e : K.add (mvec (toSemi K) n0 f0 x1 i) (mvec (toSemi K) bm dBm y1 i)
        = K.add (b i) (mvec (toSemi K) n0 f0 a0 i) := hy1 i hi
    show K.add (mvec (toSemi K) n0 f0 (vadd K x1 (vneg K a0)) i) (mvec (toSemi K) bm dBm y1 i) = b i
    rw [mvec_add, mvec_neg]
    have e2 : K.add (K.add (mvec (toSemi K) n0 f0 x1 i) (K.neg (mvec (toSemi K) n0 f0 a0 i))) (mvec (toSemi K) bm dBm y1 i)
        = K.add (K.add (mvec (toSemi K) n0 f0 x1 i) (mvec (toSemi K) bm dBm y1 i)) (K.neg (mvec (toSemi K) n0 f0 a0 i)) := by
      lib_ring
    rw [e2, e]; lib_ring

end LibAcyclicCone

#print axioms LibAcyclicCone.acyclic_cone
