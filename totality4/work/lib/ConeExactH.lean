/-
  lib/ConeExactH.lean — T46 shared library: exactness of H(B) → H(Cone f) → H(A[1]) at H(Cone f)
  (notation of lib/ConeComplex). A cone cocycle (a, b) (a ∈ A^(n+1), b ∈ B^n, d_A a = 0, f a + d_B b = 0) whose
  first component is a coboundary a = d_A a0 differs from (0, b') by the cone coboundary D(−a0, 0), where
  b' = b + f0 a0 is a cocycle of B (chain map d_B f0 = f d_A).
    cone_exactH_fst    first component of D(−a0, 0) is a
    cone_exactH_snd    b − (second component of D(−a0, 0)) = b + f0 a0
    cone_exactH_cocyc  b + f0 a0 is a cocycle of B
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConeComplex

namespace LibConeExactH
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibConeComplex

variable {R : Type} (K : CRing R)

section X
variable (n0 a1 bm b0 b1 : Nat) (dA0 dBm dB f0 f : Nat → Nat → R)

/-- **First component of D(−a0, 0) is d_A a0 = a.** -/
theorem cone_exactH_fst (a a0 : Nat → R) (ha : VEq a1 (mvec (toSemi K) n0 dA0 a0) a) :
    VEq a1 (coneFst K n0 dA0 (vneg K a0)) a := fun i hi => by
  show K.neg (mvec (toSemi K) n0 dA0 (vneg K a0) i) = a i
  rw [mvec_neg, ha i hi]; lib_ring

/-- **Second component: b minus that of D(−a0, 0) is b + f0 a0.** -/
theorem cone_exactH_snd (a0 b : Nat → R) (i : Nat) :
    K.add (b i) (K.neg (coneSnd K n0 bm dBm f0 (vneg K a0) (vzero K) i))
      = vadd K b (mvec (toSemi K) n0 f0 a0) i := by
  show K.add (b i) (K.neg (K.add (mvec (toSemi K) n0 f0 (vneg K a0) i) (mvec (toSemi K) bm dBm (vzero K) i)))
    = K.add (b i) (mvec (toSemi K) n0 f0 a0 i)
  rw [mvec_neg, mvec_zero]; lib_ring

/-- **b + f0 a0 is a cocycle of B.** -/
theorem cone_exactH_cocyc
    (hsq : ∀ x i, i < b1 → mvec (toSemi K) b0 dB (mvec (toSemi K) n0 f0 x) i
      = mvec (toSemi K) a1 f (mvec (toSemi K) n0 dA0 x) i)
    (a a0 b : Nat → R) (ha : VEq a1 (mvec (toSemi K) n0 dA0 a0) a)
    (hab : VEq b1 (coneSnd K a1 b0 dB f a b) (vzero K)) :
    Ker K b1 b0 dB (vadd K b (mvec (toSemi K) n0 f0 a0)) := fun i hi => by
  have e : K.add (mvec (toSemi K) a1 f a i) (mvec (toSemi K) b0 dB b i) = K.zero := hab i hi
  rw [mvec_add, hsq a0 i hi, mvec_congr K a1 f _ a ha i, ← e]; lib_ring

end X
end LibConeExactH

#print axioms LibConeExactH.cone_exactH_fst
#print axioms LibConeExactH.cone_exactH_snd
#print axioms LibConeExactH.cone_exactH_cocyc
