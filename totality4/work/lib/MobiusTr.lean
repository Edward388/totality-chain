/-
  lib/MobiusTr.lean — T46 shared library: Möbius transformations z ↦ (a z + b)/(c z + d) over a commutative ring with
  an inverse function inv (x ≠ 0 ⇒ x inv x = 1), on M2 of lib/HamSplit.
    jz, num, mob        j(M, z) = c z + d,  num(M, z) = a z + b,  M z = num(M, z) inv j(M, z)
    mul_ne_zero         x ≠ 0, y ≠ 0 ⇒ x y ≠ 0
    inv_mul             inv (x y) = inv x inv y
    jz_cocycle          j(PQ, z) = j(P, Qz) j(Q, z)              (j(Q, z) ≠ 0)
    num_mul             num(PQ, z) = a_P num(Q, z) + b_P j(Q, z)
    mob_mul             (PQ) z = P (Q z)                         (j(Q, z) ≠ 0, j(P, Qz) ≠ 0)
    mob_id, jz_id       I z = z (1 ≠ 0), j(I, z) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SL2Elem

namespace LibMobiusTr
open DetChain LibRing LibHamSplit LibSL2Elem

variable {R : Type} (K : CRing R) (inv : R → R) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

def jz (M : M2 R) (z : R) : R := K.add (K.mul M.m10 z) M.m11
def num (M : M2 R) (z : R) : R := K.add (K.mul M.m00 z) M.m01
def mob (M : M2 R) (z : R) : R := K.mul (num K M z) (inv (jz K M z))

include hinv in
theorem mul_ne_zero {x y : R} (hx : x ≠ K.zero) (hy : y ≠ K.zero) : K.mul x y ≠ K.zero := fun h => by
  apply hx
  calc x = K.mul (K.mul x y) (inv y) := by
          rw [show K.mul (K.mul x y) (inv y) = K.mul x (K.mul y (inv y)) by lib_ring, hinv y hy]; lib_ring
    _ = K.zero := by rw [h]; lib_ring

include hinv in
theorem inv_mul {x y : R} (hx : x ≠ K.zero) (hy : y ≠ K.zero) : inv (K.mul x y) = K.mul (inv x) (inv y) := by
  have hxy := hinv _ (mul_ne_zero K inv hinv hx hy)
  have h1 := hinv x hx
  have h2 := hinv y hy
  calc inv (K.mul x y) = K.mul (inv (K.mul x y)) (K.mul K.one K.one) := by lib_ring
    _ = K.mul (inv (K.mul x y)) (K.mul (K.mul x (inv x)) (K.mul y (inv y))) := by rw [h1, h2]
    _ = K.mul (K.mul (K.mul x y) (inv (K.mul x y))) (K.mul (inv x) (inv y)) := by lib_ring
    _ = _ := by rw [hxy]; lib_ring

include hinv in
/-- **Automorphy cocycle**: j(PQ, z) = j(P, Qz) j(Q, z). -/
theorem jz_cocycle (P Q : M2 R) (z : R) (hQ : jz K Q z ≠ K.zero) :
    jz K (mmul K P Q) z = K.mul (jz K P (mob K inv Q z)) (jz K Q z) := by
  have hu := hinv _ hQ
  calc jz K (mmul K P Q) z = K.add (K.mul (K.mul P.m10 (num K Q z)) K.one) (K.mul P.m11 (jz K Q z)) := by
        simp only [jz, mmul, num]; lib_ring
    _ = K.add (K.mul (K.mul P.m10 (num K Q z)) (K.mul (jz K Q z) (inv (jz K Q z)))) (K.mul P.m11 (jz K Q z)) := by
        rw [hu]
    _ = K.mul (jz K P (mob K inv Q z)) (jz K Q z) := by
        simp only [mob]; generalize jz K Q z = J; generalize inv J = u; simp only [jz]; lib_ring

theorem num_mul (P Q : M2 R) (z : R) :
    num K (mmul K P Q) z = K.add (K.mul P.m00 (num K Q z)) (K.mul P.m01 (jz K Q z)) := by
  simp only [num, jz, mmul]; lib_ring

include hinv in
/-- **Composition**: (PQ) z = P (Q z). -/
theorem mob_mul (P Q : M2 R) (z : R) (hQ : jz K Q z ≠ K.zero) (hP : jz K P (mob K inv Q z) ≠ K.zero) :
    mob K inv (mmul K P Q) z = mob K inv P (mob K inv Q z) := by
  have hJ := hinv _ hQ
  show K.mul (num K (mmul K P Q) z) (inv (jz K (mmul K P Q) z)) = K.mul (num K P (mob K inv Q z)) (inv (jz K P (mob K inv Q z)))
  rw [jz_cocycle K inv hinv P Q z hQ, inv_mul K inv hinv hP hQ, num_mul]
  generalize jz K P (mob K inv Q z) = Jp
  have e : num K P (mob K inv Q z) = K.add (K.mul P.m00 (K.mul (num K Q z) (inv (jz K Q z)))) P.m01 := rfl
  rw [e]
  generalize num K Q z = n at *
  generalize jz K Q z = J at *
  calc K.mul (K.add (K.mul P.m00 n) (K.mul P.m01 J)) (K.mul (inv Jp) (inv J))
        = K.add (K.mul (K.mul P.m00 n) (K.mul (inv Jp) (inv J))) (K.mul (K.mul P.m01 (inv Jp)) (K.mul J (inv J))) := by lib_ring
    _ = _ := by rw [hJ]; lib_ring

theorem jz_id (z : R) : jz K (id2 K) z = K.one := by simp only [jz, id2]; lib_ring

include hinv in
theorem mob_id (h10 : K.one ≠ K.zero) (z : R) : mob K inv (id2 K) z = z := by
  show K.mul (num K (id2 K) z) (inv (jz K (id2 K) z)) = z
  rw [jz_id]
  have hn : num K (id2 K) z = z := by simp only [num, id2]; lib_ring
  rw [hn, show inv K.one = K.mul K.one (inv K.one) by lib_ring, hinv K.one h10]; lib_ring

end LibMobiusTr

#print axioms LibMobiusTr.mul_ne_zero
#print axioms LibMobiusTr.inv_mul
#print axioms LibMobiusTr.jz_cocycle
#print axioms LibMobiusTr.num_mul
#print axioms LibMobiusTr.mob_mul
#print axioms LibMobiusTr.jz_id
#print axioms LibMobiusTr.mob_id
