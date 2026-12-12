/-
  bsd/DblInt.lean — T39 (goal G906a3-1): the doubling slope of E_n : y² = x(x − n)(x + n) in the integer model.
  If x·d² = u and y·d³ = v (x = u/d², y = v/d³), then
      dbl_int     (x² + n²)·(2vd) = (u² + n²d⁴)·(2y)
  so x(2R) = ((x² + n²)/(2y))² = ((u² + n²d⁴)/(2vd))² whenever 2y and 2vd are invertible; and
      num_mod     u² + n²d⁴ ≡ u² (mod d)  (as an identity: u² + n²d⁴ = u² + d·(n²d³))
  which gives gcd(u² + n²d⁴, d) = gcd(u², d) for the denominator comparison (G906a3-2).
  Over any commutative ring. Lean 4 core plus lib/RingTac (lib_ring).
-/
import lib.RingTac

namespace DblInt
open DetChain LibRing

variable {R : Type} (K : CRing R)

/-- u² + n²d⁴. -/
def numI (n u d : R) : R := K.add (K.mul u u) (K.mul (K.mul n n) (K.mul (K.mul d d) (K.mul d d)))

theorem dbl_int (n x y u v d : R) (hu : K.mul x (K.mul d d) = u) (hv : K.mul y (K.mul (K.mul d d) d) = v) :
    K.mul (K.add (K.mul x x) (K.mul n n)) (K.mul (K.add v v) d)
      = K.mul (numI K n u d) (K.add y y) := by
  rw [← hu, ← hv]; unfold numI; lib_ring

theorem num_mod (n u d : R) :
    numI K n u d = K.add (K.mul u u) (K.mul d (K.mul (K.mul n n) (K.mul (K.mul d d) d))) := by
  unfold numI; lib_ring

end DblInt

#print axioms DblInt.dbl_int
#print axioms DblInt.num_mod
