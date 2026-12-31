/-
  lib/AdjDual.lean — T46 shared library, cycle 638 (G422): local-factor coefficients of the adjugate (= inverse·det) — duality.

  Any commutative ring, c = CharPolyC.c, d = det:
    adj2_c    2×2: c₁(adj M) = c₁(M), c₂(adj M) = c₂(M)          (if det = 1 then adj M = M⁻¹)
    adj3_c    3×3: c₁(adj M) = c₂(M), c₂(adj M) = d·c₁(M), c₃(adj M) = d²
  (Local factor of the contragredient representation π̃: c_k(M⁻¹) = c_{n−k}(M)/d.)
  Lean 4 core only, no axioms.
-/
import lib.Newton5
import lib.MatSmall

namespace LibAdjDual
open DetChain LibRing LibSum LibSemi LibMat LibCharPolyC LibCharThree

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

def adj2 : Nat → Nat → R := fun i j =>
  cond (Nat.beq i 0) (cond (Nat.beq j 0) (M 1 1) (K.neg (M 0 1))) (cond (Nat.beq j 0) (K.neg (M 1 0)) (M 0 0))

theorem adj2_c : c K 1 2 (adj2 K M) = c K 1 2 M ∧ c K 2 2 (adj2 K M) = c K 2 2 M := by
  obtain ⟨a1, a2⟩ := LibKronC3.c_two K (adj2 K M)
  obtain ⟨b1, b2⟩ := LibKronC3.c_two K M
  rw [a1, a2, b1, b2]
  unfold adj2; dsimp only [Nat.beq, cond]
  exact ⟨by lib_ring, by lib_ring⟩

theorem a00 : LibMatSmall.adj3 K M 0 0 = (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))) := rfl
theorem a01 : LibMatSmall.adj3 K M 0 1 = (K.neg (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1))))) := rfl
theorem a02 : LibMatSmall.adj3 K M 0 2 = (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1)))) := rfl
theorem a10 : LibMatSmall.adj3 K M 1 0 = (K.neg (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0))))) := rfl
theorem a11 : LibMatSmall.adj3 K M 1 1 = (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0)))) := rfl
theorem a12 : LibMatSmall.adj3 K M 1 2 = (K.neg (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0))))) := rfl
theorem a20 : LibMatSmall.adj3 K M 2 0 = (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0)))) := rfl
theorem a21 : LibMatSmall.adj3 K M 2 1 = (K.neg (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0))))) := rfl
theorem a22 : LibMatSmall.adj3 K M 2 2 = (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) := rfl

theorem adj3_c : c K 1 3 (LibMatSmall.adj3 K M) = c K 2 3 M
    ∧ c K 2 3 (LibMatSmall.adj3 K M) = K.mul (c K 3 3 M) (c K 1 3 M)
    ∧ c K 3 3 (LibMatSmall.adj3 K M) = K.mul (c K 3 3 M) (c K 3 3 M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [c1_3 K (LibMatSmall.adj3 K M), c2_3 K M]; (try rw [a00 K M]); (try rw [a01 K M]); (try rw [a02 K M]); (try rw [a10 K M]); (try rw [a11 K M]); (try rw [a12 K M]); (try rw [a20 K M]); (try rw [a21 K M]); (try rw [a22 K M]); lib_ring
  · rw [c2_3 K (LibMatSmall.adj3 K M), c3_3 K M, c1_3 K M]; (try rw [a00 K M]); (try rw [a01 K M]); (try rw [a02 K M]); (try rw [a10 K M]); (try rw [a11 K M]); (try rw [a12 K M]); (try rw [a20 K M]); (try rw [a21 K M]); (try rw [a22 K M]); lib_ring
  · rw [c3_3 K (LibMatSmall.adj3 K M), c3_3 K M]; (try rw [a00 K M]); (try rw [a01 K M]); (try rw [a02 K M]); (try rw [a10 K M]); (try rw [a11 K M]); (try rw [a12 K M]); (try rw [a20 K M]); (try rw [a21 K M]); (try rw [a22 K M]); lib_ring

end LibAdjDual

#print axioms LibAdjDual.adj2_c
#print axioms LibAdjDual.adj3_c

#print axioms LibAdjDual.a00
#print axioms LibAdjDual.a01
#print axioms LibAdjDual.a02
#print axioms LibAdjDual.a10
#print axioms LibAdjDual.a11
#print axioms LibAdjDual.a12
#print axioms LibAdjDual.a20
#print axioms LibAdjDual.a21
#print axioms LibAdjDual.a22
