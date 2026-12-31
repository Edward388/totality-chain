/-
  lib/ContRight.lean — T46 shared library, cycle 405 (G80): right-end expansion of continuants.

    right_rec    K_{n+2}(a, g) = a_{n+1} K_{n+1}(a, g) − g_n K_n(a, g)
    det_right    tridiagonal: det T_{n+2} = a_{n+1} det T_{n+1} − b_n c_n det T_n   (leading part of the same a, b, c)
  (the definition is the left-end expansion; the right end follows by two-step strong induction. Left and right transfer matrices give the same value — the core of the reversal symmetry.)
  Lean 4 core only, no axioms.
-/
import lib.FibCont

namespace LibContRight
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibTridiag LibContinuant

variable {R : Type} (K : CRing R)

def RR (n : Nat) : Prop := ∀ a g : Nat → R,
  cont K a g (n + 2) = K.add (K.mul (a (n + 1)) (cont K a g (n + 1))) (K.neg (K.mul (g n) (cont K a g n)))

theorem right_aux : ∀ n, RR K n ∧ RR K (n + 1)
  | 0 => by
    refine ⟨fun a g => ?_, fun a g => ?_⟩
    · show K.add (K.mul (a 0) (a 1)) (K.neg (K.mul (g 0) K.one)) = K.add (K.mul (a 1) (a 0)) (K.neg (K.mul (g 0) K.one))
      lib_ring
    · show K.add (K.mul (a 0) (K.add (K.mul (a 1) (a 2)) (K.neg (K.mul (g 1) K.one)))) (K.neg (K.mul (g 0) (a 2)))
        = K.add (K.mul (a 2) (K.add (K.mul (a 0) (a 1)) (K.neg (K.mul (g 0) K.one)))) (K.neg (K.mul (g 1) (a 0)))
      lib_ring
  | n + 1 => by
    have ⟨r0, r1⟩ := right_aux n
    refine ⟨r1, fun a g => ?_⟩
    -- K_{n+4}(a) = a₀ K_{n+3}(a') − g₀ K_{n+2}(a'')
    show K.add (K.mul (a 0) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 3)))
        (K.neg (K.mul (g 0) (cont K (fun i => a (i + 2)) (fun i => g (i + 2)) (n + 2)))) = _
    rw [r1 (fun i => a (i + 1)) (fun i => g (i + 1)), r0 (fun i => a (i + 2)) (fun i => g (i + 2))]
    show K.add (K.mul (a 0) (K.add (K.mul (a (n + 3)) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 2)))
          (K.neg (K.mul (g (n + 2)) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1))))))
        (K.neg (K.mul (g 0) (K.add (K.mul (a (n + 3)) (cont K (fun i => a (i + 2)) (fun i => g (i + 2)) (n + 1)))
          (K.neg (K.mul (g (n + 2)) (cont K (fun i => a (i + 2)) (fun i => g (i + 2)) n))))))
      = K.add (K.mul (a (n + 3)) (K.add (K.mul (a 0) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 2)))
        (K.neg (K.mul (g 0) (cont K (fun i => a (i + 2)) (fun i => g (i + 2)) (n + 1))))))
      (K.neg (K.mul (g (n + 2)) (K.add (K.mul (a 0) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1)))
        (K.neg (K.mul (g 0) (cont K (fun i => a (i + 2)) (fun i => g (i + 2)) n))))))
    generalize cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 2) = P2
    generalize cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1) = P1
    generalize cont K (fun i => a (i + 2)) (fun i => g (i + 2)) (n + 1) = Q1
    generalize cont K (fun i => a (i + 2)) (fun i => g (i + 2)) n = Q0
    lib_ring

/-- **K_{n+2} = a_{n+1} K_{n+1} − g_n K_n.** -/
theorem right_rec (n : Nat) (a g : Nat → R) :
    cont K a g (n + 2) = K.add (K.mul (a (n + 1)) (cont K a g (n + 1))) (K.neg (K.mul (g n) (cont K a g n))) :=
  (right_aux K n).1 a g

/-- **det T_{n+2} = a_{n+1} det T_{n+1} − b_n c_n det T_n.** -/
theorem det_right (n : Nat) (a b c : Nat → R) :
    det K (n + 2) (tri K a b c) = K.add (K.mul (a (n + 1)) (det K (n + 1) (tri K a b c)))
      (K.neg (K.mul (K.mul (b n) (c n)) (det K n (tri K a b c)))) := by
  rw [det_cont, det_cont, det_cont, right_rec]

end LibContRight

#print axioms LibContRight.right_rec
#print axioms LibContRight.det_right

#print axioms LibContRight.right_aux
