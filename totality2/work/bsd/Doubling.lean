/-
  bsd/Doubling.lean — T39 cycle 163: the doubling map on E_n : y² = x³ − n²x lands in the squares.

  Lean 4 core plus DetChain (CRing), lib/RingTac. With y² = x³ − n²x and w·2y = 1 (y ≠ 0, any field), the
  doubled point has x₂ = ((x² + n²) w)², and
      x₂ − n = ((x² − 2nx − n²) w)²,     x₂ + n = ((x² + 2nx − n²) w)²
  (the polynomial core: (x² + n²)² ∓ 4n y² = (x² ∓ 2nx − n²)²). So x₂, x₂ − n, x₂ + n are squares: the image
  of 2E(K) under the descent map (x, x − n, x + n) mod squares is trivial — the step that makes the 2-descent
  map a homomorphism on E/2E (Silverman AEC X.1, cited for the rest).
-/
import lib.RingTac

namespace Doubling
open DetChain LibRing

variable {R : Type} (K : CRing R)

def sq (x : R) : R := K.mul x x
def two (x : R) : R := K.add x x

theorem core (x y n e : R) (hy : K.mul y y = K.add (K.mul x (K.mul x x)) (K.neg (K.mul (K.mul n n) x)))
    (he : K.mul e e = K.mul n n) :
    K.add (sq K (K.add (K.mul x x) (K.mul n n))) (K.neg (K.mul (two K (two K e)) (K.mul y y)))
      = sq K (K.add (K.add (K.mul x x) (K.neg (K.mul (two K e) x))) (K.neg (K.mul n n))) := by
  rw [hy]
  have h2 : K.mul n n = K.mul e e := he.symm
  rw [h2]; unfold sq two; lib_ring

theorem shift (x y n e w : R) (hy : K.mul y y = K.add (K.mul x (K.mul x x)) (K.neg (K.mul (K.mul n n) x)))
    (he : K.mul e e = K.mul n n) (hw : K.mul (two K y) w = K.one) :
    K.add (sq K (K.mul (K.add (K.mul x x) (K.mul n n)) w)) (K.neg e)
      = sq K (K.mul (K.add (K.add (K.mul x x) (K.neg (K.mul (two K e) x))) (K.neg (K.mul n n))) w) := by
  have c := core K x y n e hy he
  have e1 : K.add (sq K (K.mul (K.add (K.mul x x) (K.mul n n)) w)) (K.neg e)
      = K.add (K.mul (K.mul w w) (K.add (sq K (K.add (K.mul x x) (K.mul n n))) (K.neg (K.mul (two K (two K e)) (K.mul y y)))))
          (K.mul (K.neg e) (K.add K.one (K.neg (K.mul (K.mul (two K y) w) (K.mul (two K y) w))))) := by
    unfold sq two; lib_ring
  rw [e1, c, hw]
  unfold sq; lib_ring

/-- **Both shifts of the doubled x are squares** (e = n and e = −n). -/
theorem double_sq (x y n w : R) (hy : K.mul y y = K.add (K.mul x (K.mul x x)) (K.neg (K.mul (K.mul n n) x)))
    (hw : K.mul (two K y) w = K.one) :
    K.add (sq K (K.mul (K.add (K.mul x x) (K.mul n n)) w)) (K.neg n)
        = sq K (K.mul (K.add (K.add (K.mul x x) (K.neg (K.mul (two K n) x))) (K.neg (K.mul n n))) w) ∧
    K.add (sq K (K.mul (K.add (K.mul x x) (K.mul n n)) w)) (K.neg (K.neg n))
        = sq K (K.mul (K.add (K.add (K.mul x x) (K.neg (K.mul (two K (K.neg n)) x))) (K.neg (K.mul n n))) w) :=
  ⟨shift K x y n n w hy rfl hw,
   shift K x y n (K.neg n) w hy (by lib_ring) hw⟩

end Doubling

#print axioms Doubling.core
#print axioms Doubling.shift
#print axioms Doubling.double_sq
