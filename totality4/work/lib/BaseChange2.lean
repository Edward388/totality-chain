/-
  lib/BaseChange2.lean — T46 shared library, cycle 582 (G295, G297, G298): base change of an arbitrary 2×2 (degree k).

  Any commutative ring, A any 2×2, t = tr A, d = det A:
    bc_gen       det(I − x A^k) = 1 − s_k x + d^k x²         (s_k = Psum2.s = tr A^k;  matrix version of agent1 BaseChangeLocal, any k)
    bc_chi       det(I − x A^{k+2}) = 1 − (χ_{k+2} − dχ_k) x + d^{k+2} x²
    mpow_mpow    (A^j)^k = A^{jk}     (any n, entrywise)
  Lean 4 core only, no axioms.
-/
import lib.AdjLocal

namespace LibBaseChange2
open DetChain LibRing LibSum LibSemi LibMat LibDet LibEulerSum LibPsum2 LibSU2Char

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

/-- **det(I − xA^k) = 1 − s_k x + d^k x².** -/
theorem bc_gen (k : Nat) (x : R) :
    det K 2 (imx K (mpow (toSemi K) 2 A k) x)
      = K.add (K.add K.one (K.neg (K.mul (s K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k) x)))
          (K.mul (pw K (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k) (K.mul x x)) := by
  refine (LibGL2Inv.euler2 K (mpow (toSemi K) 2 A k) x).trans ?_
  rw [LibTrace2.tr_pow K A k, LibCircDetPow.det_mpow K 2 A k, LibDet.det_two K A]
  rfl

/-- **det(I − xA^{k+2}) = 1 − (χ_{k+2} − dχ_k)x + d^{k+2}x².** -/
theorem bc_chi (k : Nat) (x : R) :
    det K 2 (imx K (mpow (toSemi K) 2 A (k + 2)) x)
      = K.add (K.add K.one (K.neg (K.mul (K.add (chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (k + 2))
            (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k)))) x)))
          (K.mul (pw K (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (k + 2)) (K.mul x x)) := by
  rw [bc_gen, (LibSU2Adams.s_chi K _ _ k).1]

/-- **(A^j)^k = A^{jk}.** -/
theorem mpow_mpow (n j : Nat) (M : Nat → Nat → R) : ∀ k i l, i < n → l < n →
    mpow (toSemi K) n (mpow (toSemi K) n M j) k i l = mpow (toSemi K) n M (j * k) i l
  | 0, i, l, _, _ => by rw [Nat.mul_zero]; rfl
  | k + 1, i, l, hi, hl => by
    show mmul (toSemi K) n (mpow (toSemi K) n (mpow (toSemi K) n M j) k) (mpow (toSemi K) n M j) i l = _
    rw [show j * (k + 1) = j * k + j from Nat.mul_succ j k, mpow_add (toSemi K) n M (j * k) j i l hi hl]
    exact LibAdj.mmul_congr_l K n _ _ _ i l (fun m hm => mpow_mpow n j M k i m hi hm)

end LibBaseChange2

#print axioms LibBaseChange2.bc_gen
#print axioms LibBaseChange2.bc_chi
#print axioms LibBaseChange2.mpow_mpow
