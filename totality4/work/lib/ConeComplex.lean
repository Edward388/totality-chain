/-
  lib/ConeComplex.lean — T46 shared library: the mapping cone of a cochain map (notation of lib/CochainMap,
  maps in action form). Cone^n = A^(n+1) ⊕ B^n, written as a pair (a, b); differential
  D(a, b) = (−d_A a, f a + d_B b).
    cone_dd_fst    first component of D(D(a, b)) vanishes (d_A' d_A = 0)
    cone_dd_snd    second component of D(D(a, b)) vanishes (d_B' d_B = 0, f' d_A = d_B' f)
    cone_inc_fst, cone_inc_snd   the inclusion b ↦ (0, b) commutes with the differentials
    cone_proj      the projection (a, b) ↦ a sends D to −d_A (a chain map to A[1])
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibConeComplex
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

section Cone
variable (a1 a2 b0 b1 : Nat) (dA dB f : Nat → Nat → R)

/-- First component of the cone differential: −d_A a. -/
def coneFst (a : Nat → R) : Nat → R := vneg K (mvec (toSemi K) a1 dA a)
/-- Second component of the cone differential: f a + d_B b. -/
def coneSnd (a b : Nat → R) : Nat → R := vadd K (mvec (toSemi K) a1 f a) (mvec (toSemi K) b0 dB b)

/-- **D² = 0, first component.** -/
theorem cone_dd_fst (a3 : Nat) (dA' : Nat → Nat → R)
    (hA : ∀ x i, i < a3 → mvec (toSemi K) a2 dA' (mvec (toSemi K) a1 dA x) i = K.zero)
    (a : Nat → R) (i : Nat) (hi : i < a3) :
    vneg K (mvec (toSemi K) a2 dA' (coneFst K a1 dA a)) i = K.zero := by
  show K.neg (mvec (toSemi K) a2 dA' (vneg K (mvec (toSemi K) a1 dA a)) i) = K.zero
  rw [mvec_neg, hA a i hi]; lib_ring

/-- **D² = 0, second component.** -/
theorem cone_dd_snd (b2 : Nat) (dB' f' : Nat → Nat → R)
    (hB : ∀ y i, i < b2 → mvec (toSemi K) b1 dB' (mvec (toSemi K) b0 dB y) i = K.zero)
    (hf : ∀ x i, i < b2 → mvec (toSemi K) a2 f' (mvec (toSemi K) a1 dA x) i
      = mvec (toSemi K) b1 dB' (mvec (toSemi K) a1 f x) i)
    (a b : Nat → R) (i : Nat) (hi : i < b2) :
    K.add (mvec (toSemi K) a2 f' (coneFst K a1 dA a) i)
      (mvec (toSemi K) b1 dB' (coneSnd K a1 b0 dB f a b) i) = K.zero := by
  show K.add (mvec (toSemi K) a2 f' (vneg K (mvec (toSemi K) a1 dA a)) i)
      (mvec (toSemi K) b1 dB' (vadd K (mvec (toSemi K) a1 f a) (mvec (toSemi K) b0 dB b)) i) = K.zero
  rw [mvec_neg, mvec_add, hf a i hi, hB b i hi]; lib_ring

/-- **The inclusion b ↦ (0, b) is a chain map: first component of D(0, b) is 0.** -/
theorem cone_inc_fst (i : Nat) : coneFst K a1 dA (vzero K) i = K.zero := by
  show K.neg (mvec (toSemi K) a1 dA (vzero K) i) = K.zero
  rw [mvec_zero]; lib_ring

/-- **The inclusion b ↦ (0, b) is a chain map: second component of D(0, b) is d_B b.** -/
theorem cone_inc_snd (b : Nat → R) (i : Nat) :
    coneSnd K a1 b0 dB f (vzero K) b i = mvec (toSemi K) b0 dB b i := by
  show K.add (mvec (toSemi K) a1 f (vzero K) i) (mvec (toSemi K) b0 dB b i) = mvec (toSemi K) b0 dB b i
  rw [mvec_zero]; lib_ring

/-- **The projection (a, b) ↦ a sends D to −d_A.** -/
theorem cone_proj (a : Nat → R) (i : Nat) :
    K.add (coneFst K a1 dA a i) (mvec (toSemi K) a1 dA a i) = K.zero := by
  show K.add (K.neg (mvec (toSemi K) a1 dA a i)) (mvec (toSemi K) a1 dA a i) = K.zero
  lib_ring

end Cone
end LibConeComplex

#print axioms LibConeComplex.cone_dd_fst
#print axioms LibConeComplex.cone_dd_snd
#print axioms LibConeComplex.cone_inc_fst
#print axioms LibConeComplex.cone_inc_snd
#print axioms LibConeComplex.cone_proj
