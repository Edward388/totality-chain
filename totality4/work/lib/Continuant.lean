/-
  lib/Continuant.lean — T46 shared library, cycle 398 (G75): tridiagonal determinant = continuant (transfer-matrix form).

    cont a g n     continuant: K_0 = 1, K_1 = a₀, K_{n+2} = a₀ K'_{n+1} − g₀ K''_n   (' = shift by one)
    det_cont       det T_n(a, b, c) = K_n(a, bc)
    mv2 M v        2×2 matrix × 2-vector
    transfer       (K_{n+2}, K'_{n+1}) = [[a₀, −g₀], [1, 0]] · (K'_{n+1}, K''_n)
  (Tridiag.det_tri by two-step strong induction; continued-fraction denominators, discrete Schrödinger transfer matrices.)
  Lean 4 core only, no axioms.
-/
import lib.QRDiffSet

namespace LibContinuant
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibTridiag

variable {R : Type} (K : CRing R)

def cont : (Nat → R) → (Nat → R) → Nat → R
  | _, _, 0 => K.one
  | a, _, 1 => a 0
  | a, g, n + 2 => K.add (K.mul (a 0) (cont (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1)))
      (K.neg (K.mul (g 0) (cont (fun i => a (i + 2)) (fun i => g (i + 2)) n)))

theorem det_cont_aux : ∀ n, (∀ a b c : Nat → R, det K n (tri K a b c) = cont K a (fun i => K.mul (b i) (c i)) n)
    ∧ (∀ a b c : Nat → R, det K (n + 1) (tri K a b c) = cont K a (fun i => K.mul (b i) (c i)) (n + 1))
  | 0 => ⟨fun _ _ _ => rfl, fun a b c => by
      show K.add (K.mul (K.mul K.one (a 0)) K.one) K.zero = a 0; lib_ring⟩
  | n + 1 => by
    have ⟨ih0, ih1⟩ := det_cont_aux n
    refine ⟨ih1, fun a b c => ?_⟩
    rw [det_tri K n a b c, ih1, ih0]
    rfl

/-- **det T_n(a, b, c) = K_n(a, bc).** -/
theorem det_cont (n : Nat) (a b c : Nat → R) :
    det K n (tri K a b c) = cont K a (fun i => K.mul (b i) (c i)) n := (det_cont_aux K n).1 a b c

def mv2 (m11 m12 m21 m22 v1 v2 : R) : R × R := (K.add (K.mul m11 v1) (K.mul m12 v2), K.add (K.mul m21 v1) (K.mul m22 v2))

/-- **Transfer matrix: (K_{n+2}, K'_{n+1}) = M₀ (K'_{n+1}, K''_n).** -/
theorem transfer (a g : Nat → R) (n : Nat) :
    (cont K a g (n + 2), cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1))
      = mv2 K (a 0) (K.neg (g 0)) K.one K.zero
          (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1)) (cont K (fun i => a (i + 2)) (fun i => g (i + 2)) n) := by
  show (K.add (K.mul (a 0) _) (K.neg (K.mul (g 0) _)), _) = (K.add _ _, K.add _ _)
  generalize cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1) = P
  generalize cont K (fun i => a (i + 2)) (fun i => g (i + 2)) n = Q
  have e1 : K.add (K.mul (a 0) P) (K.neg (K.mul (g 0) Q)) = K.add (K.mul (a 0) P) (K.mul (K.neg (g 0)) Q) := by lib_ring
  have e2 : P = K.add (K.mul K.one P) (K.mul K.zero Q) := by lib_ring
  rw [← e1, ← e2]

end LibContinuant

#print axioms LibContinuant.det_cont
#print axioms LibContinuant.transfer

#print axioms LibContinuant.det_cont_aux
