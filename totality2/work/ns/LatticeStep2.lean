/-
  ns/LatticeStep2.lean — T37 cycle 1952 (goal G859c2b1, piece a): the per-shell inequality for the weight |k|^{-2}
  (the low-shell weight of the Agmon cut), over a commutative ring with a nonnegative cone. With A·iA = 1, B·iB = 1,
  B = A + 1 and a nonnegative W with C·(A + B) + W = 81·A²B²:
    inv2_diff   iA² − iB² = (A + B)·iA²·iB²
    step2_le    C·(iA² − iB²) ≤ 81
  i.e. a shell of at most (2j+1)³ modes contributes at most 81 to the Abel sum of |k|^{-2}: Σ_{|k|∞ ≤ K} |k|∞^{-2} ≤ 81K.

  Lean 4 core plus ns/LatticeStep, lib/RingTac.
-/
import ns.LatticeStep

namespace LatticeStep2
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

def p2 (x : R) : R := K.mul x x

theorem inv2_diff (A B iA iB : R) (hA : K.mul A iA = K.one) (hB : K.mul B iB = K.one) (hBA : B = K.add A K.one) :
    K.add (p2 K iA) (K.neg (p2 K iB)) = K.mul (K.add A B) (K.mul (p2 K iA) (p2 K iB)) := by
  unfold p2
  have e1 : K.mul (K.add A B) (K.mul (K.mul iA iA) (K.mul iB iB))
      = K.add (K.mul (K.mul (K.mul B iB) (K.mul B iB)) (K.mul iA iA))
          (K.neg (K.mul (K.mul (K.mul A iA) (K.mul A iA)) (K.mul iB iB))) := by
    rw [hBA]; lib_ring
  rw [e1, hA, hB]; lib_ring

theorem step2_le (A B iA iB C W : R) (hA : K.mul A iA = K.one) (hB : K.mul B iB = K.one) (hBA : B = K.add A K.one)
    (hW : P.nn W) (hCW : K.add (K.mul C (K.add A B)) W = K.mul (castN K 81) (K.mul (p2 K A) (p2 K B))) :
    Le K P (K.mul C (K.add (p2 K iA) (K.neg (p2 K iB)))) (castN K 81) := by
  have hq : P.nn (K.mul (p2 K iA) (p2 K iB)) := P.nn_mul _ _ (P.nn_sq iA) (P.nn_sq iB)
  refine ⟨K.mul W (K.mul (p2 K iA) (p2 K iB)), P.nn_mul _ _ hW hq, ?_⟩
  rw [inv2_diff K A B iA iB hA hB hBA]
  have e2 : K.add (K.mul C (K.mul (K.add A B) (K.mul (p2 K iA) (p2 K iB)))) (K.mul W (K.mul (p2 K iA) (p2 K iB)))
      = K.mul (K.add (K.mul C (K.add A B)) W) (K.mul (p2 K iA) (p2 K iB)) := by lib_ring
  rw [e2, hCW]
  unfold p2
  have e3 : K.mul (K.mul (castN K 81) (K.mul (K.mul A A) (K.mul B B))) (K.mul (K.mul iA iA) (K.mul iB iB))
      = K.mul (castN K 81) (K.mul (K.mul (K.mul A iA) (K.mul A iA)) (K.mul (K.mul B iB) (K.mul B iB))) := by lib_ring
  rw [e3, hA, hB]; lib_ring

end Gen

end LatticeStep2

#print axioms LatticeStep2.inv2_diff
#print axioms LatticeStep2.step2_le
