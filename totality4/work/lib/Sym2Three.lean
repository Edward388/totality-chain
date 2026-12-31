/-
  lib/Sym2Three.lean — T46 shared library, cycle 589 (G307): symmetric square Sym² of a 3×3 matrix (6×6).

  Any commutative ring, basis e_ae_b (a ≤ b): (0,0), (0,1), (0,2), (1,1), (1,2), (2,2);
  the (cd, ab) entry of Sym²M = the e_ce_d coefficient of (Me_a)(Me_b) (M_ca M_db + M_da M_cb if c < d, M_ca M_cb if c = d):
    tr_sym2        tr Sym²M = c₁² − c₂  (= h₂)
    sym2_mul       Sym²(MN) = Sym²M · Sym²N   (functoriality, 36 entries)
  (Matrix version of the GL3 → GL6 symmetric-square lift; for agent1 Sym²·RS.)
  Lean 4 core only, no axioms.
-/
import lib.Ext2Pow

namespace LibSym2Three
open DetChain LibRing LibSum LibSemi LibMat

variable {R : Type} (K : CRing R)

def sym2 (M : Nat → Nat → R) : Nat → Nat → R := fun i j =>
  (cond (Nat.beq i 0) (cond (Nat.beq j 0) (K.mul (M 0 0) (M 0 0)) (cond (Nat.beq j 1) (K.mul (M 0 0) (M 0 1)) (cond (Nat.beq j 2) (K.mul (M 0 0) (M 0 2)) (cond (Nat.beq j 3) (K.mul (M 0 1) (M 0 1)) (cond (Nat.beq j 4) (K.mul (M 0 1) (M 0 2)) (K.mul (M 0 2) (M 0 2))))))) (cond (Nat.beq i 1) (cond (Nat.beq j 0) (K.add (K.mul (M 0 0) (M 1 0)) (K.mul (M 1 0) (M 0 0))) (cond (Nat.beq j 1) (K.add (K.mul (M 0 0) (M 1 1)) (K.mul (M 1 0) (M 0 1))) (cond (Nat.beq j 2) (K.add (K.mul (M 0 0) (M 1 2)) (K.mul (M 1 0) (M 0 2))) (cond (Nat.beq j 3) (K.add (K.mul (M 0 1) (M 1 1)) (K.mul (M 1 1) (M 0 1))) (cond (Nat.beq j 4) (K.add (K.mul (M 0 1) (M 1 2)) (K.mul (M 1 1) (M 0 2))) (K.add (K.mul (M 0 2) (M 1 2)) (K.mul (M 1 2) (M 0 2)))))))) (cond (Nat.beq i 2) (cond (Nat.beq j 0) (K.add (K.mul (M 0 0) (M 2 0)) (K.mul (M 2 0) (M 0 0))) (cond (Nat.beq j 1) (K.add (K.mul (M 0 0) (M 2 1)) (K.mul (M 2 0) (M 0 1))) (cond (Nat.beq j 2) (K.add (K.mul (M 0 0) (M 2 2)) (K.mul (M 2 0) (M 0 2))) (cond (Nat.beq j 3) (K.add (K.mul (M 0 1) (M 2 1)) (K.mul (M 2 1) (M 0 1))) (cond (Nat.beq j 4) (K.add (K.mul (M 0 1) (M 2 2)) (K.mul (M 2 1) (M 0 2))) (K.add (K.mul (M 0 2) (M 2 2)) (K.mul (M 2 2) (M 0 2)))))))) (cond (Nat.beq i 3) (cond (Nat.beq j 0) (K.mul (M 1 0) (M 1 0)) (cond (Nat.beq j 1) (K.mul (M 1 0) (M 1 1)) (cond (Nat.beq j 2) (K.mul (M 1 0) (M 1 2)) (cond (Nat.beq j 3) (K.mul (M 1 1) (M 1 1)) (cond (Nat.beq j 4) (K.mul (M 1 1) (M 1 2)) (K.mul (M 1 2) (M 1 2))))))) (cond (Nat.beq i 4) (cond (Nat.beq j 0) (K.add (K.mul (M 1 0) (M 2 0)) (K.mul (M 2 0) (M 1 0))) (cond (Nat.beq j 1) (K.add (K.mul (M 1 0) (M 2 1)) (K.mul (M 2 0) (M 1 1))) (cond (Nat.beq j 2) (K.add (K.mul (M 1 0) (M 2 2)) (K.mul (M 2 0) (M 1 2))) (cond (Nat.beq j 3) (K.add (K.mul (M 1 1) (M 2 1)) (K.mul (M 2 1) (M 1 1))) (cond (Nat.beq j 4) (K.add (K.mul (M 1 1) (M 2 2)) (K.mul (M 2 1) (M 1 2))) (K.add (K.mul (M 1 2) (M 2 2)) (K.mul (M 2 2) (M 1 2)))))))) (cond (Nat.beq j 0) (K.mul (M 2 0) (M 2 0)) (cond (Nat.beq j 1) (K.mul (M 2 0) (M 2 1)) (cond (Nat.beq j 2) (K.mul (M 2 0) (M 2 2)) (cond (Nat.beq j 3) (K.mul (M 2 1) (M 2 1)) (cond (Nat.beq j 4) (K.mul (M 2 1) (M 2 2)) (K.mul (M 2 2) (M 2 2))))))))))))

theorem tr_sym2 (M : Nat → Nat → R) : trace (toSemi K) 6 (sym2 K M) = K.add (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (K.add (K.add (M 0 0) (M 1 1)) (M 2 2))) (K.neg (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))) := by
  show (K.add (K.mul (M 0 0) (M 0 0)) (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.mul (M 1 0) (M 0 1))) (K.add (K.add (K.mul (M 0 0) (M 2 2)) (K.mul (M 2 0) (M 0 2))) (K.add (K.mul (M 1 1) (M 1 1)) (K.add (K.add (K.mul (M 1 1) (M 2 2)) (K.mul (M 2 1) (M 1 2))) (K.add (K.mul (M 2 2) (M 2 2)) K.zero)))))) = _
  lib_ring

variable (M N : Nat → Nat → R)

theorem mul_0_0 : sym2 K (mmul (toSemi K) 3 M N) 0 0 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 0 0 := by
  show (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero)))) = (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (K.mul (N 0 0) (N 0 0))) (K.add (K.mul (K.mul (M 0 0) (M 0 1)) (K.add (K.mul (N 0 0) (N 1 0)) (K.mul (N 1 0) (N 0 0)))) (K.add (K.mul (K.mul (M 0 0) (M 0 2)) (K.add (K.mul (N 0 0) (N 2 0)) (K.mul (N 2 0) (N 0 0)))) (K.add (K.mul (K.mul (M 0 1) (M 0 1)) (K.mul (N 1 0) (N 1 0))) (K.add (K.mul (K.mul (M 0 1) (M 0 2)) (K.add (K.mul (N 1 0) (N 2 0)) (K.mul (N 2 0) (N 1 0)))) (K.add (K.mul (K.mul (M 0 2) (M 0 2)) (K.mul (N 2 0) (N 2 0))) K.zero))))))
  lib_ring
theorem mul_0_1 : sym2 K (mmul (toSemi K) 3 M N) 0 1 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 0 1 := by
  show (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero)))) = (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (K.mul (N 0 0) (N 0 1))) (K.add (K.mul (K.mul (M 0 0) (M 0 1)) (K.add (K.mul (N 0 0) (N 1 1)) (K.mul (N 1 0) (N 0 1)))) (K.add (K.mul (K.mul (M 0 0) (M 0 2)) (K.add (K.mul (N 0 0) (N 2 1)) (K.mul (N 2 0) (N 0 1)))) (K.add (K.mul (K.mul (M 0 1) (M 0 1)) (K.mul (N 1 0) (N 1 1))) (K.add (K.mul (K.mul (M 0 1) (M 0 2)) (K.add (K.mul (N 1 0) (N 2 1)) (K.mul (N 2 0) (N 1 1)))) (K.add (K.mul (K.mul (M 0 2) (M 0 2)) (K.mul (N 2 0) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_0_2 : sym2 K (mmul (toSemi K) 3 M N) 0 2 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 0 2 := by
  show (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero)))) = (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (K.mul (N 0 0) (N 0 2))) (K.add (K.mul (K.mul (M 0 0) (M 0 1)) (K.add (K.mul (N 0 0) (N 1 2)) (K.mul (N 1 0) (N 0 2)))) (K.add (K.mul (K.mul (M 0 0) (M 0 2)) (K.add (K.mul (N 0 0) (N 2 2)) (K.mul (N 2 0) (N 0 2)))) (K.add (K.mul (K.mul (M 0 1) (M 0 1)) (K.mul (N 1 0) (N 1 2))) (K.add (K.mul (K.mul (M 0 1) (M 0 2)) (K.add (K.mul (N 1 0) (N 2 2)) (K.mul (N 2 0) (N 1 2)))) (K.add (K.mul (K.mul (M 0 2) (M 0 2)) (K.mul (N 2 0) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_0_3 : sym2 K (mmul (toSemi K) 3 M N) 0 3 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 0 3 := by
  show (K.mul (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))) (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero)))) = (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (K.mul (N 0 1) (N 0 1))) (K.add (K.mul (K.mul (M 0 0) (M 0 1)) (K.add (K.mul (N 0 1) (N 1 1)) (K.mul (N 1 1) (N 0 1)))) (K.add (K.mul (K.mul (M 0 0) (M 0 2)) (K.add (K.mul (N 0 1) (N 2 1)) (K.mul (N 2 1) (N 0 1)))) (K.add (K.mul (K.mul (M 0 1) (M 0 1)) (K.mul (N 1 1) (N 1 1))) (K.add (K.mul (K.mul (M 0 1) (M 0 2)) (K.add (K.mul (N 1 1) (N 2 1)) (K.mul (N 2 1) (N 1 1)))) (K.add (K.mul (K.mul (M 0 2) (M 0 2)) (K.mul (N 2 1) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_0_4 : sym2 K (mmul (toSemi K) 3 M N) 0 4 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 0 4 := by
  show (K.mul (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))) (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero)))) = (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (K.mul (N 0 1) (N 0 2))) (K.add (K.mul (K.mul (M 0 0) (M 0 1)) (K.add (K.mul (N 0 1) (N 1 2)) (K.mul (N 1 1) (N 0 2)))) (K.add (K.mul (K.mul (M 0 0) (M 0 2)) (K.add (K.mul (N 0 1) (N 2 2)) (K.mul (N 2 1) (N 0 2)))) (K.add (K.mul (K.mul (M 0 1) (M 0 1)) (K.mul (N 1 1) (N 1 2))) (K.add (K.mul (K.mul (M 0 1) (M 0 2)) (K.add (K.mul (N 1 1) (N 2 2)) (K.mul (N 2 1) (N 1 2)))) (K.add (K.mul (K.mul (M 0 2) (M 0 2)) (K.mul (N 2 1) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_0_5 : sym2 K (mmul (toSemi K) 3 M N) 0 5 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 0 5 := by
  show (K.mul (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))) (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero)))) = (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (K.mul (N 0 2) (N 0 2))) (K.add (K.mul (K.mul (M 0 0) (M 0 1)) (K.add (K.mul (N 0 2) (N 1 2)) (K.mul (N 1 2) (N 0 2)))) (K.add (K.mul (K.mul (M 0 0) (M 0 2)) (K.add (K.mul (N 0 2) (N 2 2)) (K.mul (N 2 2) (N 0 2)))) (K.add (K.mul (K.mul (M 0 1) (M 0 1)) (K.mul (N 1 2) (N 1 2))) (K.add (K.mul (K.mul (M 0 1) (M 0 2)) (K.add (K.mul (N 1 2) (N 2 2)) (K.mul (N 2 2) (N 1 2)))) (K.add (K.mul (K.mul (M 0 2) (M 0 2)) (K.mul (N 2 2) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_1_0 : sym2 K (mmul (toSemi K) 3 M N) 1 0 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 1 0 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero)))) (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 0)) (K.mul (M 1 0) (M 0 0))) (K.mul (N 0 0) (N 0 0))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.mul (M 1 0) (M 0 1))) (K.add (K.mul (N 0 0) (N 1 0)) (K.mul (N 1 0) (N 0 0)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.mul (M 1 0) (M 0 2))) (K.add (K.mul (N 0 0) (N 2 0)) (K.mul (N 2 0) (N 0 0)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 1)) (K.mul (M 1 1) (M 0 1))) (K.mul (N 1 0) (N 1 0))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.mul (M 1 1) (M 0 2))) (K.add (K.mul (N 1 0) (N 2 0)) (K.mul (N 2 0) (N 1 0)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 1 2)) (K.mul (M 1 2) (M 0 2))) (K.mul (N 2 0) (N 2 0))) K.zero))))))
  lib_ring
theorem mul_1_1 : sym2 K (mmul (toSemi K) 3 M N) 1 1 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 1 1 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero)))) (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 0)) (K.mul (M 1 0) (M 0 0))) (K.mul (N 0 0) (N 0 1))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.mul (M 1 0) (M 0 1))) (K.add (K.mul (N 0 0) (N 1 1)) (K.mul (N 1 0) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.mul (M 1 0) (M 0 2))) (K.add (K.mul (N 0 0) (N 2 1)) (K.mul (N 2 0) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 1)) (K.mul (M 1 1) (M 0 1))) (K.mul (N 1 0) (N 1 1))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.mul (M 1 1) (M 0 2))) (K.add (K.mul (N 1 0) (N 2 1)) (K.mul (N 2 0) (N 1 1)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 1 2)) (K.mul (M 1 2) (M 0 2))) (K.mul (N 2 0) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_1_2 : sym2 K (mmul (toSemi K) 3 M N) 1 2 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 1 2 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero)))) (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 0)) (K.mul (M 1 0) (M 0 0))) (K.mul (N 0 0) (N 0 2))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.mul (M 1 0) (M 0 1))) (K.add (K.mul (N 0 0) (N 1 2)) (K.mul (N 1 0) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.mul (M 1 0) (M 0 2))) (K.add (K.mul (N 0 0) (N 2 2)) (K.mul (N 2 0) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 1)) (K.mul (M 1 1) (M 0 1))) (K.mul (N 1 0) (N 1 2))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.mul (M 1 1) (M 0 2))) (K.add (K.mul (N 1 0) (N 2 2)) (K.mul (N 2 0) (N 1 2)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 1 2)) (K.mul (M 1 2) (M 0 2))) (K.mul (N 2 0) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_1_3 : sym2 K (mmul (toSemi K) 3 M N) 1 3 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 1 3 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))) (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero)))) (K.mul (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero))) (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 0)) (K.mul (M 1 0) (M 0 0))) (K.mul (N 0 1) (N 0 1))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.mul (M 1 0) (M 0 1))) (K.add (K.mul (N 0 1) (N 1 1)) (K.mul (N 1 1) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.mul (M 1 0) (M 0 2))) (K.add (K.mul (N 0 1) (N 2 1)) (K.mul (N 2 1) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 1)) (K.mul (M 1 1) (M 0 1))) (K.mul (N 1 1) (N 1 1))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.mul (M 1 1) (M 0 2))) (K.add (K.mul (N 1 1) (N 2 1)) (K.mul (N 2 1) (N 1 1)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 1 2)) (K.mul (M 1 2) (M 0 2))) (K.mul (N 2 1) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_1_4 : sym2 K (mmul (toSemi K) 3 M N) 1 4 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 1 4 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero)))) (K.mul (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero))) (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 0)) (K.mul (M 1 0) (M 0 0))) (K.mul (N 0 1) (N 0 2))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.mul (M 1 0) (M 0 1))) (K.add (K.mul (N 0 1) (N 1 2)) (K.mul (N 1 1) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.mul (M 1 0) (M 0 2))) (K.add (K.mul (N 0 1) (N 2 2)) (K.mul (N 2 1) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 1)) (K.mul (M 1 1) (M 0 1))) (K.mul (N 1 1) (N 1 2))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.mul (M 1 1) (M 0 2))) (K.add (K.mul (N 1 1) (N 2 2)) (K.mul (N 2 1) (N 1 2)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 1 2)) (K.mul (M 1 2) (M 0 2))) (K.mul (N 2 1) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_1_5 : sym2 K (mmul (toSemi K) 3 M N) 1 5 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 1 5 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero)))) (K.mul (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero))) (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 0)) (K.mul (M 1 0) (M 0 0))) (K.mul (N 0 2) (N 0 2))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.mul (M 1 0) (M 0 1))) (K.add (K.mul (N 0 2) (N 1 2)) (K.mul (N 1 2) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.mul (M 1 0) (M 0 2))) (K.add (K.mul (N 0 2) (N 2 2)) (K.mul (N 2 2) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 1)) (K.mul (M 1 1) (M 0 1))) (K.mul (N 1 2) (N 1 2))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.mul (M 1 1) (M 0 2))) (K.add (K.mul (N 1 2) (N 2 2)) (K.mul (N 2 2) (N 1 2)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 1 2)) (K.mul (M 1 2) (M 0 2))) (K.mul (N 2 2) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_2_0 : sym2 K (mmul (toSemi K) 3 M N) 2 0 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 2 0 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero))) (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 0)) (K.mul (M 2 0) (M 0 0))) (K.mul (N 0 0) (N 0 0))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 1)) (K.mul (M 2 0) (M 0 1))) (K.add (K.mul (N 0 0) (N 1 0)) (K.mul (N 1 0) (N 0 0)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 2)) (K.mul (M 2 0) (M 0 2))) (K.add (K.mul (N 0 0) (N 2 0)) (K.mul (N 2 0) (N 0 0)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 1)) (K.mul (M 2 1) (M 0 1))) (K.mul (N 1 0) (N 1 0))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 2)) (K.mul (M 2 1) (M 0 2))) (K.add (K.mul (N 1 0) (N 2 0)) (K.mul (N 2 0) (N 1 0)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 2 2)) (K.mul (M 2 2) (M 0 2))) (K.mul (N 2 0) (N 2 0))) K.zero))))))
  lib_ring
theorem mul_2_1 : sym2 K (mmul (toSemi K) 3 M N) 2 1 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 2 1 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero))) (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 0)) (K.mul (M 2 0) (M 0 0))) (K.mul (N 0 0) (N 0 1))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 1)) (K.mul (M 2 0) (M 0 1))) (K.add (K.mul (N 0 0) (N 1 1)) (K.mul (N 1 0) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 2)) (K.mul (M 2 0) (M 0 2))) (K.add (K.mul (N 0 0) (N 2 1)) (K.mul (N 2 0) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 1)) (K.mul (M 2 1) (M 0 1))) (K.mul (N 1 0) (N 1 1))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 2)) (K.mul (M 2 1) (M 0 2))) (K.add (K.mul (N 1 0) (N 2 1)) (K.mul (N 2 0) (N 1 1)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 2 2)) (K.mul (M 2 2) (M 0 2))) (K.mul (N 2 0) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_2_2 : sym2 K (mmul (toSemi K) 3 M N) 2 2 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 2 2 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero))) (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 0)) (K.mul (M 2 0) (M 0 0))) (K.mul (N 0 0) (N 0 2))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 1)) (K.mul (M 2 0) (M 0 1))) (K.add (K.mul (N 0 0) (N 1 2)) (K.mul (N 1 0) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 2)) (K.mul (M 2 0) (M 0 2))) (K.add (K.mul (N 0 0) (N 2 2)) (K.mul (N 2 0) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 1)) (K.mul (M 2 1) (M 0 1))) (K.mul (N 1 0) (N 1 2))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 2)) (K.mul (M 2 1) (M 0 2))) (K.add (K.mul (N 1 0) (N 2 2)) (K.mul (N 2 0) (N 1 2)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 2 2)) (K.mul (M 2 2) (M 0 2))) (K.mul (N 2 0) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_2_3 : sym2 K (mmul (toSemi K) 3 M N) 2 3 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 2 3 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))) (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero))) (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 0)) (K.mul (M 2 0) (M 0 0))) (K.mul (N 0 1) (N 0 1))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 1)) (K.mul (M 2 0) (M 0 1))) (K.add (K.mul (N 0 1) (N 1 1)) (K.mul (N 1 1) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 2)) (K.mul (M 2 0) (M 0 2))) (K.add (K.mul (N 0 1) (N 2 1)) (K.mul (N 2 1) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 1)) (K.mul (M 2 1) (M 0 1))) (K.mul (N 1 1) (N 1 1))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 2)) (K.mul (M 2 1) (M 0 2))) (K.add (K.mul (N 1 1) (N 2 1)) (K.mul (N 2 1) (N 1 1)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 2 2)) (K.mul (M 2 2) (M 0 2))) (K.mul (N 2 1) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_2_4 : sym2 K (mmul (toSemi K) 3 M N) 2 4 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 2 4 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero))) (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 0)) (K.mul (M 2 0) (M 0 0))) (K.mul (N 0 1) (N 0 2))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 1)) (K.mul (M 2 0) (M 0 1))) (K.add (K.mul (N 0 1) (N 1 2)) (K.mul (N 1 1) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 2)) (K.mul (M 2 0) (M 0 2))) (K.add (K.mul (N 0 1) (N 2 2)) (K.mul (N 2 1) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 1)) (K.mul (M 2 1) (M 0 1))) (K.mul (N 1 1) (N 1 2))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 2)) (K.mul (M 2 1) (M 0 2))) (K.add (K.mul (N 1 1) (N 2 2)) (K.mul (N 2 1) (N 1 2)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 2 2)) (K.mul (M 2 2) (M 0 2))) (K.mul (N 2 1) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_2_5 : sym2 K (mmul (toSemi K) 3 M N) 2 5 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 2 5 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero))) (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 0)) (K.mul (M 2 0) (M 0 0))) (K.mul (N 0 2) (N 0 2))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 1)) (K.mul (M 2 0) (M 0 1))) (K.add (K.mul (N 0 2) (N 1 2)) (K.mul (N 1 2) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 2)) (K.mul (M 2 0) (M 0 2))) (K.add (K.mul (N 0 2) (N 2 2)) (K.mul (N 2 2) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 1)) (K.mul (M 2 1) (M 0 1))) (K.mul (N 1 2) (N 1 2))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 2)) (K.mul (M 2 1) (M 0 2))) (K.add (K.mul (N 1 2) (N 2 2)) (K.mul (N 2 2) (N 1 2)))) (K.add (K.mul (K.add (K.mul (M 0 2) (M 2 2)) (K.mul (M 2 2) (M 0 2))) (K.mul (N 2 2) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_3_0 : sym2 K (mmul (toSemi K) 3 M N) 3 0 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 3 0 := by
  show (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero)))) = (K.add (K.mul (K.mul (M 1 0) (M 1 0)) (K.mul (N 0 0) (N 0 0))) (K.add (K.mul (K.mul (M 1 0) (M 1 1)) (K.add (K.mul (N 0 0) (N 1 0)) (K.mul (N 1 0) (N 0 0)))) (K.add (K.mul (K.mul (M 1 0) (M 1 2)) (K.add (K.mul (N 0 0) (N 2 0)) (K.mul (N 2 0) (N 0 0)))) (K.add (K.mul (K.mul (M 1 1) (M 1 1)) (K.mul (N 1 0) (N 1 0))) (K.add (K.mul (K.mul (M 1 1) (M 1 2)) (K.add (K.mul (N 1 0) (N 2 0)) (K.mul (N 2 0) (N 1 0)))) (K.add (K.mul (K.mul (M 1 2) (M 1 2)) (K.mul (N 2 0) (N 2 0))) K.zero))))))
  lib_ring
theorem mul_3_1 : sym2 K (mmul (toSemi K) 3 M N) 3 1 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 3 1 := by
  show (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero)))) = (K.add (K.mul (K.mul (M 1 0) (M 1 0)) (K.mul (N 0 0) (N 0 1))) (K.add (K.mul (K.mul (M 1 0) (M 1 1)) (K.add (K.mul (N 0 0) (N 1 1)) (K.mul (N 1 0) (N 0 1)))) (K.add (K.mul (K.mul (M 1 0) (M 1 2)) (K.add (K.mul (N 0 0) (N 2 1)) (K.mul (N 2 0) (N 0 1)))) (K.add (K.mul (K.mul (M 1 1) (M 1 1)) (K.mul (N 1 0) (N 1 1))) (K.add (K.mul (K.mul (M 1 1) (M 1 2)) (K.add (K.mul (N 1 0) (N 2 1)) (K.mul (N 2 0) (N 1 1)))) (K.add (K.mul (K.mul (M 1 2) (M 1 2)) (K.mul (N 2 0) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_3_2 : sym2 K (mmul (toSemi K) 3 M N) 3 2 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 3 2 := by
  show (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero)))) = (K.add (K.mul (K.mul (M 1 0) (M 1 0)) (K.mul (N 0 0) (N 0 2))) (K.add (K.mul (K.mul (M 1 0) (M 1 1)) (K.add (K.mul (N 0 0) (N 1 2)) (K.mul (N 1 0) (N 0 2)))) (K.add (K.mul (K.mul (M 1 0) (M 1 2)) (K.add (K.mul (N 0 0) (N 2 2)) (K.mul (N 2 0) (N 0 2)))) (K.add (K.mul (K.mul (M 1 1) (M 1 1)) (K.mul (N 1 0) (N 1 2))) (K.add (K.mul (K.mul (M 1 1) (M 1 2)) (K.add (K.mul (N 1 0) (N 2 2)) (K.mul (N 2 0) (N 1 2)))) (K.add (K.mul (K.mul (M 1 2) (M 1 2)) (K.mul (N 2 0) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_3_3 : sym2 K (mmul (toSemi K) 3 M N) 3 3 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 3 3 := by
  show (K.mul (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero))) (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero)))) = (K.add (K.mul (K.mul (M 1 0) (M 1 0)) (K.mul (N 0 1) (N 0 1))) (K.add (K.mul (K.mul (M 1 0) (M 1 1)) (K.add (K.mul (N 0 1) (N 1 1)) (K.mul (N 1 1) (N 0 1)))) (K.add (K.mul (K.mul (M 1 0) (M 1 2)) (K.add (K.mul (N 0 1) (N 2 1)) (K.mul (N 2 1) (N 0 1)))) (K.add (K.mul (K.mul (M 1 1) (M 1 1)) (K.mul (N 1 1) (N 1 1))) (K.add (K.mul (K.mul (M 1 1) (M 1 2)) (K.add (K.mul (N 1 1) (N 2 1)) (K.mul (N 2 1) (N 1 1)))) (K.add (K.mul (K.mul (M 1 2) (M 1 2)) (K.mul (N 2 1) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_3_4 : sym2 K (mmul (toSemi K) 3 M N) 3 4 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 3 4 := by
  show (K.mul (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero)))) = (K.add (K.mul (K.mul (M 1 0) (M 1 0)) (K.mul (N 0 1) (N 0 2))) (K.add (K.mul (K.mul (M 1 0) (M 1 1)) (K.add (K.mul (N 0 1) (N 1 2)) (K.mul (N 1 1) (N 0 2)))) (K.add (K.mul (K.mul (M 1 0) (M 1 2)) (K.add (K.mul (N 0 1) (N 2 2)) (K.mul (N 2 1) (N 0 2)))) (K.add (K.mul (K.mul (M 1 1) (M 1 1)) (K.mul (N 1 1) (N 1 2))) (K.add (K.mul (K.mul (M 1 1) (M 1 2)) (K.add (K.mul (N 1 1) (N 2 2)) (K.mul (N 2 1) (N 1 2)))) (K.add (K.mul (K.mul (M 1 2) (M 1 2)) (K.mul (N 2 1) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_3_5 : sym2 K (mmul (toSemi K) 3 M N) 3 5 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 3 5 := by
  show (K.mul (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero)))) = (K.add (K.mul (K.mul (M 1 0) (M 1 0)) (K.mul (N 0 2) (N 0 2))) (K.add (K.mul (K.mul (M 1 0) (M 1 1)) (K.add (K.mul (N 0 2) (N 1 2)) (K.mul (N 1 2) (N 0 2)))) (K.add (K.mul (K.mul (M 1 0) (M 1 2)) (K.add (K.mul (N 0 2) (N 2 2)) (K.mul (N 2 2) (N 0 2)))) (K.add (K.mul (K.mul (M 1 1) (M 1 1)) (K.mul (N 1 2) (N 1 2))) (K.add (K.mul (K.mul (M 1 1) (M 1 2)) (K.add (K.mul (N 1 2) (N 2 2)) (K.mul (N 2 2) (N 1 2)))) (K.add (K.mul (K.mul (M 1 2) (M 1 2)) (K.mul (N 2 2) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_4_0 : sym2 K (mmul (toSemi K) 3 M N) 4 0 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 4 0 := by
  show (K.add (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 0)) (K.mul (M 2 0) (M 1 0))) (K.mul (N 0 0) (N 0 0))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 1)) (K.mul (M 2 0) (M 1 1))) (K.add (K.mul (N 0 0) (N 1 0)) (K.mul (N 1 0) (N 0 0)))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 2)) (K.mul (M 2 0) (M 1 2))) (K.add (K.mul (N 0 0) (N 2 0)) (K.mul (N 2 0) (N 0 0)))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 1)) (K.mul (M 2 1) (M 1 1))) (K.mul (N 1 0) (N 1 0))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 2)) (K.mul (M 2 1) (M 1 2))) (K.add (K.mul (N 1 0) (N 2 0)) (K.mul (N 2 0) (N 1 0)))) (K.add (K.mul (K.add (K.mul (M 1 2) (M 2 2)) (K.mul (M 2 2) (M 1 2))) (K.mul (N 2 0) (N 2 0))) K.zero))))))
  lib_ring
theorem mul_4_1 : sym2 K (mmul (toSemi K) 3 M N) 4 1 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 4 1 := by
  show (K.add (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 0)) (K.mul (M 2 0) (M 1 0))) (K.mul (N 0 0) (N 0 1))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 1)) (K.mul (M 2 0) (M 1 1))) (K.add (K.mul (N 0 0) (N 1 1)) (K.mul (N 1 0) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 2)) (K.mul (M 2 0) (M 1 2))) (K.add (K.mul (N 0 0) (N 2 1)) (K.mul (N 2 0) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 1)) (K.mul (M 2 1) (M 1 1))) (K.mul (N 1 0) (N 1 1))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 2)) (K.mul (M 2 1) (M 1 2))) (K.add (K.mul (N 1 0) (N 2 1)) (K.mul (N 2 0) (N 1 1)))) (K.add (K.mul (K.add (K.mul (M 1 2) (M 2 2)) (K.mul (M 2 2) (M 1 2))) (K.mul (N 2 0) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_4_2 : sym2 K (mmul (toSemi K) 3 M N) 4 2 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 4 2 := by
  show (K.add (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 0)) (K.mul (M 2 0) (M 1 0))) (K.mul (N 0 0) (N 0 2))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 1)) (K.mul (M 2 0) (M 1 1))) (K.add (K.mul (N 0 0) (N 1 2)) (K.mul (N 1 0) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 2)) (K.mul (M 2 0) (M 1 2))) (K.add (K.mul (N 0 0) (N 2 2)) (K.mul (N 2 0) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 1)) (K.mul (M 2 1) (M 1 1))) (K.mul (N 1 0) (N 1 2))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 2)) (K.mul (M 2 1) (M 1 2))) (K.add (K.mul (N 1 0) (N 2 2)) (K.mul (N 2 0) (N 1 2)))) (K.add (K.mul (K.add (K.mul (M 1 2) (M 2 2)) (K.mul (M 2 2) (M 1 2))) (K.mul (N 2 0) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_4_3 : sym2 K (mmul (toSemi K) 3 M N) 4 3 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 4 3 := by
  show (K.add (K.mul (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero))) (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero))) (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 0)) (K.mul (M 2 0) (M 1 0))) (K.mul (N 0 1) (N 0 1))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 1)) (K.mul (M 2 0) (M 1 1))) (K.add (K.mul (N 0 1) (N 1 1)) (K.mul (N 1 1) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 2)) (K.mul (M 2 0) (M 1 2))) (K.add (K.mul (N 0 1) (N 2 1)) (K.mul (N 2 1) (N 0 1)))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 1)) (K.mul (M 2 1) (M 1 1))) (K.mul (N 1 1) (N 1 1))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 2)) (K.mul (M 2 1) (M 1 2))) (K.add (K.mul (N 1 1) (N 2 1)) (K.mul (N 2 1) (N 1 1)))) (K.add (K.mul (K.add (K.mul (M 1 2) (M 2 2)) (K.mul (M 2 2) (M 1 2))) (K.mul (N 2 1) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_4_4 : sym2 K (mmul (toSemi K) 3 M N) 4 4 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 4 4 := by
  show (K.add (K.mul (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 0)) (K.mul (M 2 0) (M 1 0))) (K.mul (N 0 1) (N 0 2))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 1)) (K.mul (M 2 0) (M 1 1))) (K.add (K.mul (N 0 1) (N 1 2)) (K.mul (N 1 1) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 2)) (K.mul (M 2 0) (M 1 2))) (K.add (K.mul (N 0 1) (N 2 2)) (K.mul (N 2 1) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 1)) (K.mul (M 2 1) (M 1 1))) (K.mul (N 1 1) (N 1 2))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 2)) (K.mul (M 2 1) (M 1 2))) (K.add (K.mul (N 1 1) (N 2 2)) (K.mul (N 2 1) (N 1 2)))) (K.add (K.mul (K.add (K.mul (M 1 2) (M 2 2)) (K.mul (M 2 2) (M 1 2))) (K.mul (N 2 1) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_4_5 : sym2 K (mmul (toSemi K) 3 M N) 4 5 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 4 5 := by
  show (K.add (K.mul (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) (K.mul (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero))))) = (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 0)) (K.mul (M 2 0) (M 1 0))) (K.mul (N 0 2) (N 0 2))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 1)) (K.mul (M 2 0) (M 1 1))) (K.add (K.mul (N 0 2) (N 1 2)) (K.mul (N 1 2) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 2)) (K.mul (M 2 0) (M 1 2))) (K.add (K.mul (N 0 2) (N 2 2)) (K.mul (N 2 2) (N 0 2)))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 1)) (K.mul (M 2 1) (M 1 1))) (K.mul (N 1 2) (N 1 2))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 2)) (K.mul (M 2 1) (M 1 2))) (K.add (K.mul (N 1 2) (N 2 2)) (K.mul (N 2 2) (N 1 2)))) (K.add (K.mul (K.add (K.mul (M 1 2) (M 2 2)) (K.mul (M 2 2) (M 1 2))) (K.mul (N 2 2) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_5_0 : sym2 K (mmul (toSemi K) 3 M N) 5 0 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 5 0 := by
  show (K.mul (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero)))) = (K.add (K.mul (K.mul (M 2 0) (M 2 0)) (K.mul (N 0 0) (N 0 0))) (K.add (K.mul (K.mul (M 2 0) (M 2 1)) (K.add (K.mul (N 0 0) (N 1 0)) (K.mul (N 1 0) (N 0 0)))) (K.add (K.mul (K.mul (M 2 0) (M 2 2)) (K.add (K.mul (N 0 0) (N 2 0)) (K.mul (N 2 0) (N 0 0)))) (K.add (K.mul (K.mul (M 2 1) (M 2 1)) (K.mul (N 1 0) (N 1 0))) (K.add (K.mul (K.mul (M 2 1) (M 2 2)) (K.add (K.mul (N 1 0) (N 2 0)) (K.mul (N 2 0) (N 1 0)))) (K.add (K.mul (K.mul (M 2 2) (M 2 2)) (K.mul (N 2 0) (N 2 0))) K.zero))))))
  lib_ring
theorem mul_5_1 : sym2 K (mmul (toSemi K) 3 M N) 5 1 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 5 1 := by
  show (K.mul (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero)))) = (K.add (K.mul (K.mul (M 2 0) (M 2 0)) (K.mul (N 0 0) (N 0 1))) (K.add (K.mul (K.mul (M 2 0) (M 2 1)) (K.add (K.mul (N 0 0) (N 1 1)) (K.mul (N 1 0) (N 0 1)))) (K.add (K.mul (K.mul (M 2 0) (M 2 2)) (K.add (K.mul (N 0 0) (N 2 1)) (K.mul (N 2 0) (N 0 1)))) (K.add (K.mul (K.mul (M 2 1) (M 2 1)) (K.mul (N 1 0) (N 1 1))) (K.add (K.mul (K.mul (M 2 1) (M 2 2)) (K.add (K.mul (N 1 0) (N 2 1)) (K.mul (N 2 0) (N 1 1)))) (K.add (K.mul (K.mul (M 2 2) (M 2 2)) (K.mul (N 2 0) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_5_2 : sym2 K (mmul (toSemi K) 3 M N) 5 2 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 5 2 := by
  show (K.mul (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) = (K.add (K.mul (K.mul (M 2 0) (M 2 0)) (K.mul (N 0 0) (N 0 2))) (K.add (K.mul (K.mul (M 2 0) (M 2 1)) (K.add (K.mul (N 0 0) (N 1 2)) (K.mul (N 1 0) (N 0 2)))) (K.add (K.mul (K.mul (M 2 0) (M 2 2)) (K.add (K.mul (N 0 0) (N 2 2)) (K.mul (N 2 0) (N 0 2)))) (K.add (K.mul (K.mul (M 2 1) (M 2 1)) (K.mul (N 1 0) (N 1 2))) (K.add (K.mul (K.mul (M 2 1) (M 2 2)) (K.add (K.mul (N 1 0) (N 2 2)) (K.mul (N 2 0) (N 1 2)))) (K.add (K.mul (K.mul (M 2 2) (M 2 2)) (K.mul (N 2 0) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_5_3 : sym2 K (mmul (toSemi K) 3 M N) 5 3 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 5 3 := by
  show (K.mul (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero))) (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero)))) = (K.add (K.mul (K.mul (M 2 0) (M 2 0)) (K.mul (N 0 1) (N 0 1))) (K.add (K.mul (K.mul (M 2 0) (M 2 1)) (K.add (K.mul (N 0 1) (N 1 1)) (K.mul (N 1 1) (N 0 1)))) (K.add (K.mul (K.mul (M 2 0) (M 2 2)) (K.add (K.mul (N 0 1) (N 2 1)) (K.mul (N 2 1) (N 0 1)))) (K.add (K.mul (K.mul (M 2 1) (M 2 1)) (K.mul (N 1 1) (N 1 1))) (K.add (K.mul (K.mul (M 2 1) (M 2 2)) (K.add (K.mul (N 1 1) (N 2 1)) (K.mul (N 2 1) (N 1 1)))) (K.add (K.mul (K.mul (M 2 2) (M 2 2)) (K.mul (N 2 1) (N 2 1))) K.zero))))))
  lib_ring
theorem mul_5_4 : sym2 K (mmul (toSemi K) 3 M N) 5 4 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 5 4 := by
  show (K.mul (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) = (K.add (K.mul (K.mul (M 2 0) (M 2 0)) (K.mul (N 0 1) (N 0 2))) (K.add (K.mul (K.mul (M 2 0) (M 2 1)) (K.add (K.mul (N 0 1) (N 1 2)) (K.mul (N 1 1) (N 0 2)))) (K.add (K.mul (K.mul (M 2 0) (M 2 2)) (K.add (K.mul (N 0 1) (N 2 2)) (K.mul (N 2 1) (N 0 2)))) (K.add (K.mul (K.mul (M 2 1) (M 2 1)) (K.mul (N 1 1) (N 1 2))) (K.add (K.mul (K.mul (M 2 1) (M 2 2)) (K.add (K.mul (N 1 1) (N 2 2)) (K.mul (N 2 1) (N 1 2)))) (K.add (K.mul (K.mul (M 2 2) (M 2 2)) (K.mul (N 2 1) (N 2 2))) K.zero))))))
  lib_ring
theorem mul_5_5 : sym2 K (mmul (toSemi K) 3 M N) 5 5 = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) 5 5 := by
  show (K.mul (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) = (K.add (K.mul (K.mul (M 2 0) (M 2 0)) (K.mul (N 0 2) (N 0 2))) (K.add (K.mul (K.mul (M 2 0) (M 2 1)) (K.add (K.mul (N 0 2) (N 1 2)) (K.mul (N 1 2) (N 0 2)))) (K.add (K.mul (K.mul (M 2 0) (M 2 2)) (K.add (K.mul (N 0 2) (N 2 2)) (K.mul (N 2 2) (N 0 2)))) (K.add (K.mul (K.mul (M 2 1) (M 2 1)) (K.mul (N 1 2) (N 1 2))) (K.add (K.mul (K.mul (M 2 1) (M 2 2)) (K.add (K.mul (N 1 2) (N 2 2)) (K.mul (N 2 2) (N 1 2)))) (K.add (K.mul (K.mul (M 2 2) (M 2 2)) (K.mul (N 2 2) (N 2 2))) K.zero))))))
  lib_ring

/-- **Sym²(MN) = Sym²M Sym²N** (3×3). -/
theorem sym2_mul (i j : Nat) (hi : i < 6) (hj : j < 6) :
    sym2 K (mmul (toSemi K) 3 M N) i j = mmul (toSemi K) 6 (sym2 K M) (sym2 K N) i j := by
  rcases LibCGGen2.six i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases LibCGGen2.six j hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mul_0_0 K M N
  · exact mul_0_1 K M N
  · exact mul_0_2 K M N
  · exact mul_0_3 K M N
  · exact mul_0_4 K M N
  · exact mul_0_5 K M N
  · exact mul_1_0 K M N
  · exact mul_1_1 K M N
  · exact mul_1_2 K M N
  · exact mul_1_3 K M N
  · exact mul_1_4 K M N
  · exact mul_1_5 K M N
  · exact mul_2_0 K M N
  · exact mul_2_1 K M N
  · exact mul_2_2 K M N
  · exact mul_2_3 K M N
  · exact mul_2_4 K M N
  · exact mul_2_5 K M N
  · exact mul_3_0 K M N
  · exact mul_3_1 K M N
  · exact mul_3_2 K M N
  · exact mul_3_3 K M N
  · exact mul_3_4 K M N
  · exact mul_3_5 K M N
  · exact mul_4_0 K M N
  · exact mul_4_1 K M N
  · exact mul_4_2 K M N
  · exact mul_4_3 K M N
  · exact mul_4_4 K M N
  · exact mul_4_5 K M N
  · exact mul_5_0 K M N
  · exact mul_5_1 K M N
  · exact mul_5_2 K M N
  · exact mul_5_3 K M N
  · exact mul_5_4 K M N
  · exact mul_5_5 K M N

end LibSym2Three

#print axioms LibSym2Three.tr_sym2
#print axioms LibSym2Three.sym2_mul

#print axioms LibSym2Three.mul_0_0
#print axioms LibSym2Three.mul_0_1
#print axioms LibSym2Three.mul_0_2
#print axioms LibSym2Three.mul_0_3
#print axioms LibSym2Three.mul_0_4
#print axioms LibSym2Three.mul_0_5
#print axioms LibSym2Three.mul_1_0
#print axioms LibSym2Three.mul_1_1
#print axioms LibSym2Three.mul_1_2
#print axioms LibSym2Three.mul_1_3
#print axioms LibSym2Three.mul_1_4
#print axioms LibSym2Three.mul_1_5
#print axioms LibSym2Three.mul_2_0
#print axioms LibSym2Three.mul_2_1
#print axioms LibSym2Three.mul_2_2
#print axioms LibSym2Three.mul_2_3
#print axioms LibSym2Three.mul_2_4
#print axioms LibSym2Three.mul_2_5
#print axioms LibSym2Three.mul_3_0
#print axioms LibSym2Three.mul_3_1
#print axioms LibSym2Three.mul_3_2
#print axioms LibSym2Three.mul_3_3
#print axioms LibSym2Three.mul_3_4
#print axioms LibSym2Three.mul_3_5
#print axioms LibSym2Three.mul_4_0
#print axioms LibSym2Three.mul_4_1
#print axioms LibSym2Three.mul_4_2
#print axioms LibSym2Three.mul_4_3
#print axioms LibSym2Three.mul_4_4
#print axioms LibSym2Three.mul_4_5
#print axioms LibSym2Three.mul_5_0
#print axioms LibSym2Three.mul_5_1
#print axioms LibSym2Three.mul_5_2
#print axioms LibSym2Three.mul_5_3
#print axioms LibSym2Three.mul_5_4
#print axioms LibSym2Three.mul_5_5
