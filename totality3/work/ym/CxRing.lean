/-
  ym/CxRing — T45, G35b-1: the complex pairs R × R over any commutative ring K form a commutative ring (CxRing K),
  with real part re and conjugation. Lean 4 core only, no axioms.
-/
import ym.CxPair

namespace CxRing

open YMChain CxPair

variable {R : Type} (K : DetChain.CRing R)

def ring : DetChain.CRing (Cx R) where
  add := cadd K
  mul := cmul K
  neg := cneg K
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc := fun a b c => by dsimp only [cadd]; congr 1 <;> lib_ring
  add_comm := fun a b => by dsimp only [cadd]; congr 1 <;> lib_ring
  zero_add := fun a => by dsimp only [cadd]; congr 1 <;> lib_ring
  add_neg := fun a => by dsimp only [cadd, cneg]; congr 1 <;> lib_ring
  mul_assoc := fun a b c => cmul_assoc K a b c
  mul_comm := fun a b => cmul_comm K a b
  one_mul := fun a => by dsimp only [cmul]; congr 1 <;> lib_ring
  distrib := fun a b c => cmul_add K a b c

/-- real part of a product with a conjugate: Re(z w̄) = z₁w₁ + z₂w₂ (a Gram term) -/
theorem re_mul_conj (z w : Cx R) : (cmul K z (cconj K w)).1 = K.add (K.mul z.1 w.1) (K.mul z.2 w.2) := by
  dsimp only [cmul, cconj]; lib_ring

end CxRing

#print axioms CxRing.ring
#print axioms CxRing.re_mul_conj
