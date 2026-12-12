/-
  lib/Tridiag.lean — T46 shared library, cycle 375 (G50): determinant recurrence for tridiagonal matrices.

    tri a b c      T_ii = a_i, T_{i,i+1} = b_i, T_{i+1,i} = c_i, all else 0
    det_tri        det T_{n+2}(a, b, c) = a₀ det T_{n+1}(a', b', c') − b₀c₀ det T_n(a'', b'', c'')
                   (f' = f(· + 1), f'' = f(· + 2); recurrence for continued-fraction denominators / discrete Schrödinger transfer matrices)
  (First-row expansion: the column-1 minor has first column with only c₀ → det_trans then det_row0_single.)
  Lean 4 core only, no axioms.
-/
import lib.CompanionEig
import lib.DetCol

namespace LibTridiag
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R)

def tri (a b c : Nat → R) : Nat → Nat → R := fun i j =>
  cond (Nat.beq i j) (a i) (cond (Nat.beq (i + 1) j) (b i) (cond (Nat.beq i (j + 1)) (c j) K.zero))

/-- **det T_{n+2} = a₀ det T' − b₀ c₀ det T''.** -/
theorem det_tri (n : Nat) (a b c : Nat → R) :
    det K (n + 2) (tri K a b c)
      = K.add (K.mul (a 0) (det K (n + 1) (tri K (fun i => a (i + 1)) (fun i => b (i + 1)) (fun i => c (i + 1)))))
          (K.neg (K.mul (K.mul (b 0) (c 0))
            (det K n (tri K (fun i => a (i + 2)) (fun i => b (i + 2)) (fun i => c (i + 2)))))) := by
  rw [LibDetUpper.det_split0 K (n + 1) (tri K a b c), LibDetKernel.sum_split0 K n]
  -- column 0
  have h0 : det K (n + 1) (minor (tri K a b c) 0)
      = det K (n + 1) (tri K (fun i => a (i + 1)) (fun i => b (i + 1)) (fun i => c (i + 1))) :=
    det_ext K (n + 1) _ _ (fun i k _ _ => rfl)
  -- columns from 2 on are 0
  have hz : sum (toSemi K) (fun k => K.mul (K.mul (sg K (1 + (k + 1))) (tri K a b c 0 (1 + (k + 1))))
      (det K (n + 1) (minor (tri K a b c) (1 + (k + 1))))) (rng n) = K.zero := by
    rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun k => by
      rw [show 1 + (k + 1) = k + 2 by lib_nat]
      show K.mul (K.mul (sg K (k + 2)) (cond (Nat.beq 0 (k + 2)) (a 0) (cond (Nat.beq 1 (k + 2)) (b 0)
        (cond (Nat.beq 0 (k + 2 + 1)) (c (k + 2)) K.zero)))) _ = K.zero
      show K.mul (K.mul (sg K (k + 2)) K.zero) _ = K.zero
      lib_ring)]
    exact sum_zero (toSemi K) _
  -- column 1
  have h1 : det K (n + 1) (minor (tri K a b c) (1 + 0))
      = K.mul (c 0) (det K n (tri K (fun i => a (i + 2)) (fun i => b (i + 2)) (fun i => c (i + 2)))) := by
    rw [← LibDetCol.tr K (minor (tri K a b c) (1 + 0)) (n + 1)]
    rw [LibDetKernel.det_row0_single K n (fun i j => minor (tri K a b c) (1 + 0) j i) 0 (Nat.zero_lt_succ n) (fun j _ hj0 => by
      cases j with
      | zero => exact absurd rfl hj0
      | succ j' => rfl)]
    have hm : det K n (minor (fun i j => minor (tri K a b c) (1 + 0) j i) 0)
        = det K n (fun i j => tri K (fun i => a (i + 2)) (fun i => b (i + 2)) (fun i => c (i + 2)) j i) :=
      det_ext K n _ _ (fun i k _ _ => rfl)
    rw [hm, LibDetCol.tr]
    show K.mul (K.mul K.one (c 0)) _ = _; lib_ring
  rw [h0, hz, h1]
  show K.add (K.mul (a 0) _) (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (b 0)) (K.mul (c 0) _)) K.zero) = _
  lib_ring

end LibTridiag

#print axioms LibTridiag.det_tri
