/-
  lib/TlatSym3Seq.lean — T46 shared library: the eigenvalue sequence of the third symmetric power, and the general
  rule that the sum of two second-order sequences satisfies the product recursion.
  For t, v of x² − a x + d (lib/TlatUpClosed, lib/TlatVseq) the k-th trace of Sym³ is
    u_k = v_{3k} + d^k v_k   ( = α^{3k} + (α²β)^k + (αβ²)^k + β^{3k} ),
  the sum of a sequence with characteristic polynomial X² − v_3 X + d³ and one with X² − a d X + d³.
    quartic_of_two  x_{k+2} = A x_{k+1} − B x_k and z_{k+2} = C z_{k+1} − D z_k imply that x + z satisfies the
                    recursion of (X² − A X + B)(X² − C X + D)
    vseq_step3      v_{3k+6} = v_3 v_{3k+3} − d³ v_{3k}
    zrec            d^{k+2} v_{k+2} = a d · d^{k+1} v_{k+1} − d³ · d^k v_k
    u0, u1          u_0 = 4, u_1 = v_3 + d a
    sym3_rec        u_{k+4} = (v_3 + ad) u_{k+3} − (2d³ + v_3 a d) u_{k+2} + d³(v_3 + ad) u_{k+1} − d⁶ u_k,
                    the recursion of the reversed Sym³ Euler factor of lib/TlatSymL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSym2Seq

namespace LibTlatSym3Seq
open DetChain LibRing LibTlatUpClosed LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- **The sum of two second-order sequences satisfies the product recursion.** -/
theorem quartic_of_two (A B C D : V) (x z : Nat → V)
    (hx : ∀ k, x (k + 2) = K.add (K.mul A (x (k + 1))) (K.neg (K.mul B (x k))))
    (hz : ∀ k, z (k + 2) = K.add (K.mul C (z (k + 1))) (K.neg (K.mul D (z k)))) (k : Nat) :
    K.add (x (k + 4)) (z (k + 4))
      = K.add (K.add (K.add
          (K.mul (K.add A C) (K.add (x (k + 3)) (z (k + 3))))
          (K.neg (K.mul (K.add (K.add B D) (K.mul A C)) (K.add (x (k + 2)) (z (k + 2))))))
          (K.mul (K.add (K.mul A D) (K.mul C B)) (K.add (x (k + 1)) (z (k + 1)))))
        (K.neg (K.mul (K.mul B D) (K.add (x k) (z k)))) := by
  have hx2 : x (k + 2) = K.add (K.mul A (x (k + 1))) (K.neg (K.mul B (x k))) := hx k
  have hx3 : x (k + 3) = K.add (K.mul A (x (k + 2))) (K.neg (K.mul B (x (k + 1)))) := hx (k + 1)
  have hx4 : x (k + 4) = K.add (K.mul A (x (k + 3))) (K.neg (K.mul B (x (k + 2)))) := hx (k + 2)
  have hz2 : z (k + 2) = K.add (K.mul C (z (k + 1))) (K.neg (K.mul D (z k))) := hz k
  have hz3 : z (k + 3) = K.add (K.mul C (z (k + 2))) (K.neg (K.mul D (z (k + 1)))) := hz (k + 1)
  have hz4 : z (k + 4) = K.add (K.mul C (z (k + 3))) (K.neg (K.mul D (z (k + 2)))) := hz (k + 2)
  rw [hx4, hz4, hx3, hz3, hx2, hz2]
  lib_ring

/-- **The step of length 3 for v on the arithmetic progression 3k.** -/
theorem vseq_step3 (a d : V) (k : Nat) :
    vseq K a d (3 * k + 6) = K.add (K.mul (vseq K a d 3) (vseq K a d (3 * k + 3)))
      (K.neg (K.mul (K.mul d (K.mul d d)) (vseq K a d (3 * k)))) := by
  have h := LibTlatVcomp.vseq_step K a d 3 (3 * k)
  have e1 : 3 + 3 + 3 * k = 3 * k + 6 := by lib_nat
  have e2 : 3 + 3 * k = 3 * k + 3 := by lib_nat
  rw [e1, e2] at h
  refine h.trans ?_
  show K.add (K.mul (vseq K a d 3) (vseq K a d (3 * k + 3)))
      (K.neg (K.mul (K.mul (K.mul (K.mul K.one d) d) d) (vseq K a d (3 * k)))) = _
  lib_ring

/-- The sequence d^k v_k. -/
def z (a d : V) (k : Nat) : V := K.mul (LibTlatUpPow.pw K d k) (vseq K a d k)

/-- **The recursion of d^k v_k.** -/
theorem zrec (a d : V) (k : Nat) :
    z K a d (k + 2) = K.add (K.mul (K.mul a d) (z K a d (k + 1))) (K.neg (K.mul (K.mul d (K.mul d d)) (z K a d k))) := by
  have p2 : LibTlatUpPow.pw K d (k + 2) = K.mul (LibTlatUpPow.pw K d k) (K.mul d d) := by
    refine (LibTlatUpPowMix.pw_add K d k 2).trans ?_
    show K.mul (LibTlatUpPow.pw K d k) (K.mul (K.mul K.one d) d) = _
    lib_ring
  have p1 : LibTlatUpPow.pw K d (k + 1) = K.mul (LibTlatUpPow.pw K d k) d := by
    refine (LibTlatUpPowMix.pw_add K d k 1).trans ?_
    show K.mul (LibTlatUpPow.pw K d k) (K.mul K.one d) = _
    lib_ring
  show K.mul (LibTlatUpPow.pw K d (k + 2)) (vseq K a d (k + 2))
    = K.add (K.mul (K.mul a d) (K.mul (LibTlatUpPow.pw K d (k + 1)) (vseq K a d (k + 1))))
      (K.neg (K.mul (K.mul d (K.mul d d)) (K.mul (LibTlatUpPow.pw K d k) (vseq K a d k))))
  rw [p2, p1]
  show K.mul (K.mul (LibTlatUpPow.pw K d k) (K.mul d d))
      (K.add (K.mul a (vseq K a d (k + 1))) (K.neg (K.mul d (vseq K a d k)))) = _
  lib_ring

/-- The k-th trace of Sym³: v_{3k} + d^k v_k. -/
def u (a d : V) (k : Nat) : V := K.add (vseq K a d (3 * k)) (z K a d k)

theorem u0 (a d : V) : u K a d 0 = K.add (K.add (K.add K.one K.one) K.one) K.one := by
  show K.add (K.add K.one K.one) (K.mul K.one (K.add K.one K.one)) = _
  lib_ring

theorem u1 (a d : V) : u K a d 1 = K.add (vseq K a d 3) (K.mul d a) := by
  show K.add (vseq K a d 3) (K.mul (K.mul K.one d) a) = _
  lib_ring

/-- **The degree-4 recursion of the Sym³ traces.** -/
theorem sym3_rec (a d : V) (k : Nat) :
    u K a d (k + 4)
      = K.add (K.add (K.add
          (K.mul (K.add (vseq K a d 3) (K.mul a d)) (u K a d (k + 3)))
          (K.neg (K.mul (K.add (K.add (K.mul d (K.mul d d)) (K.mul d (K.mul d d)))
            (K.mul (vseq K a d 3) (K.mul a d))) (u K a d (k + 2)))))
          (K.mul (K.add (K.mul (vseq K a d 3) (K.mul d (K.mul d d)))
            (K.mul (K.mul a d) (K.mul d (K.mul d d)))) (u K a d (k + 1))))
        (K.neg (K.mul (K.mul (K.mul d (K.mul d d)) (K.mul d (K.mul d d))) (u K a d k))) := by
  have hx : ∀ j, vseq K a d (3 * (j + 2)) = K.add (K.mul (vseq K a d 3) (vseq K a d (3 * (j + 1))))
      (K.neg (K.mul (K.mul d (K.mul d d)) (vseq K a d (3 * j)))) := fun j => by
    have e1 : 3 * (j + 2) = 3 * j + 6 := by lib_nat
    have e2 : 3 * (j + 1) = 3 * j + 3 := by lib_nat
    rw [e1, e2]; exact vseq_step3 K a d j
  exact quartic_of_two K (vseq K a d 3) (K.mul d (K.mul d d)) (K.mul a d) (K.mul d (K.mul d d))
    (fun j => vseq K a d (3 * j)) (z K a d) hx (zrec K a d) k
end

end LibTlatSym3Seq

#print axioms LibTlatSym3Seq.quartic_of_two
#print axioms LibTlatSym3Seq.vseq_step3
#print axioms LibTlatSym3Seq.zrec
#print axioms LibTlatSym3Seq.u0
#print axioms LibTlatSym3Seq.u1
#print axioms LibTlatSym3Seq.sym3_rec
