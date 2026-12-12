/-
  ns/LatticeStep.lean — T37 cycle 951 (goal G624c, piece 8a): the per-shell inequality over a commutative ring
  with a nonnegative cone. With A·iA = 1, B·iB = 1, B = A + 1, iA, iB ≥ 0, D = B³ + B²A + BA² + A³ and a
  nonnegative W with C·D + W = 108·A³B³ (PolyBound.poly_bound, cast):
    step_le   C·(iA⁴ − iB⁴) ≤ 108·(iA − iB),
  i.e. (2j+1)³ (j^{−4} − (j+1)^{−4}) ≤ 108 (j^{−1} − (j+1)^{−1}); summed over j this telescopes.
  Proof: iA⁴ − iB⁴ = D·iA⁴iB⁴ and iA − iB = iA·iB = A³B³·iA⁴iB⁴, so the difference is W·iA⁴iB⁴ ≥ 0.

  Lean 4 core plus NSChain (Cone, Le), lib/RingTac.
-/
import ns.DyadicLarge
import lib.RingTac

namespace LatticeStep
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

def p4 (x : R) : R := K.mul (K.mul x x) (K.mul x x)
def p3 (x : R) : R := K.mul (K.mul x x) x

theorem inv4_diff (A B iA iB : R) (hA : K.mul A iA = K.one) (hB : K.mul B iB = K.one) (hBA : B = K.add A K.one) :
    K.add (p4 K iA) (K.neg (p4 K iB)) =
      K.mul (K.add (K.add (K.add (p3 K B) (K.mul (K.mul B B) A)) (K.mul B (K.mul A A))) (p3 K A))
        (K.mul (p4 K iA) (p4 K iB)) := by
  unfold p4 p3
  -- D·iA⁴iB⁴ = (B⁴ − A⁴)·iA⁴iB⁴ = (B iB)⁴ iA⁴ − (A iA)⁴ iB⁴
  have e1 : K.mul (K.add (K.add (K.add (K.mul (K.mul B B) B) (K.mul (K.mul B B) A)) (K.mul B (K.mul A A))) (K.mul (K.mul A A) A))
        (K.mul (K.mul (K.mul iA iA) (K.mul iA iA)) (K.mul (K.mul iB iB) (K.mul iB iB)))
      = K.add (K.mul (K.mul (K.mul (K.mul B iB) (K.mul B iB)) (K.mul (K.mul B iB) (K.mul B iB))) (K.mul (K.mul iA iA) (K.mul iA iA)))
          (K.neg (K.mul (K.mul (K.mul (K.mul A iA) (K.mul A iA)) (K.mul (K.mul A iA) (K.mul A iA))) (K.mul (K.mul iB iB) (K.mul iB iB)))) := by
    rw [hBA]; lib_ring
  rw [e1, hA, hB]; lib_ring

theorem step_le (A B iA iB C W : R) (hA : K.mul A iA = K.one) (hB : K.mul B iB = K.one) (hBA : B = K.add A K.one)
    (hW : P.nn W)
    (hCW : K.add (K.mul C (K.add (K.add (K.add (p3 K B) (K.mul (K.mul B B) A)) (K.mul B (K.mul A A))) (p3 K A))) W
      = K.mul (K.mul (castN K 108) (p3 K A)) (p3 K B)) :
    Le K P (K.mul C (K.add (p4 K iA) (K.neg (p4 K iB)))) (K.mul (castN K 108) (K.add iA (K.neg iB))) := by
  have hq : P.nn (K.mul (p4 K iA) (p4 K iB)) := by
    unfold p4
    exact P.nn_mul _ _ (P.nn_mul _ _ (P.nn_sq iA) (P.nn_sq iA)) (P.nn_mul _ _ (P.nn_sq iB) (P.nn_sq iB))
  refine ⟨K.mul W (K.mul (p4 K iA) (p4 K iB)), P.nn_mul _ _ hW hq, ?_⟩
  rw [inv4_diff K A B iA iB hA hB hBA]
  generalize hD : K.add (K.add (K.add (p3 K B) (K.mul (K.mul B B) A)) (K.mul B (K.mul A A))) (p3 K A) = D at hCW
  -- C·D·q + W·q = (C·D + W)·q = 108 A³B³ q
  have e2 : K.add (K.mul C (K.mul D (K.mul (p4 K iA) (p4 K iB)))) (K.mul W (K.mul (p4 K iA) (p4 K iB)))
      = K.mul (K.add (K.mul C D) W) (K.mul (p4 K iA) (p4 K iB)) := by lib_ring
  rw [e2, hCW]
  -- 108 A³B³ iA⁴iB⁴ = 108 (A iA)³ (B iB)³ iA iB = 108 iA iB = 108 (B − A) iA iB = 108 (iA (B iB) − iB (A iA))
  unfold p3 p4
  have e3 : K.mul (K.mul (K.mul (castN K 108) (K.mul (K.mul A A) A)) (K.mul (K.mul B B) B))
        (K.mul (K.mul (K.mul iA iA) (K.mul iA iA)) (K.mul (K.mul iB iB) (K.mul iB iB)))
      = K.mul (K.mul (castN K 108) (K.mul (K.mul (K.mul A iA) (K.mul A iA)) (K.mul A iA)))
          (K.mul (K.mul (K.mul (K.mul B iB) (K.mul B iB)) (K.mul B iB)) (K.mul iA iB)) := by lib_ring
  have e4 : K.add iA (K.neg iB) = K.mul (K.add B (K.neg A)) (K.mul iA iB) := by
    have : K.mul (K.add B (K.neg A)) (K.mul iA iB) = K.add (K.mul iA (K.mul B iB)) (K.neg (K.mul iB (K.mul A iA))) := by
      lib_ring
    rw [this, hA, hB]; lib_ring
  rw [e3, e4, hA, hB, hBA]; lib_ring

end Gen

end LatticeStep

#print axioms LatticeStep.inv4_diff
#print axioms LatticeStep.step_le
