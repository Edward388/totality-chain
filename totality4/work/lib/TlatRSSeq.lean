/-
  lib/TlatRSSeq.lean — T46 shared library: the Rankin–Selberg (tensor product) sequence. The product of two
  second-order sequences satisfies the degree-4 recursion of lib/TlatSymL.rs4_factor reversed, and for the trace
  sequences v of lib/TlatVseq this is the sequence r_k = v_k(a₁,d₁) v_k(a₂,d₂) = (α₁^k+β₁^k)(α₂^k+β₂^k), the k-th
  trace of the tensor product of the two parameters.
    prod_rec   x_{k+2} = A₁x_{k+1} − B₁x_k and y_{k+2} = A₂y_{k+1} − B₂y_k imply
               (xy)_{k+4} = A₁A₂ (xy)_{k+3} − (B₁A₂² + B₂A₁² − 2B₁B₂) (xy)_{k+2}
                            + A₁A₂B₁B₂ (xy)_{k+1} − B₁²B₂² (xy)_k
    rs_rec     the same for r_k = v_k(a₁,d₁) v_k(a₂,d₂)
    r0, r1     r_0 = 4, r_1 = a₁a₂
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatRecComb

namespace LibTlatRSSeq
open DetChain LibRing LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- **The product of two second-order sequences.** -/
theorem prod_rec (A1 B1 A2 B2 : V) (x y : Nat → V)
    (hx : ∀ k, x (k + 2) = K.add (K.mul A1 (x (k + 1))) (K.neg (K.mul B1 (x k))))
    (hy : ∀ k, y (k + 2) = K.add (K.mul A2 (y (k + 1))) (K.neg (K.mul B2 (y k)))) (k : Nat) :
    K.mul (x (k + 4)) (y (k + 4))
      = K.add (K.add (K.add
          (K.mul (K.mul A1 A2) (K.mul (x (k + 3)) (y (k + 3))))
          (K.neg (K.mul (K.add (K.add (K.mul B1 (K.mul A2 A2)) (K.mul B2 (K.mul A1 A1)))
            (K.neg (K.add (K.mul B1 B2) (K.mul B1 B2)))) (K.mul (x (k + 2)) (y (k + 2))))))
          (K.mul (K.mul (K.mul A1 A2) (K.mul B1 B2)) (K.mul (x (k + 1)) (y (k + 1)))))
        (K.neg (K.mul (K.mul (K.mul B1 B1) (K.mul B2 B2)) (K.mul (x k) (y k)))) := by
  rw [hx (k + 2), hy (k + 2), hx (k + 1), hy (k + 1), hx k, hy k]
  lib_ring

/-- The Rankin–Selberg trace sequence. -/
def r (a1 d1 a2 d2 : V) (k : Nat) : V := K.mul (vseq K a1 d1 k) (vseq K a2 d2 k)

theorem r0 (a1 d1 a2 d2 : V) : r K a1 d1 a2 d2 0 = K.add (K.add (K.add K.one K.one) K.one) K.one := by
  show K.mul (K.add K.one K.one) (K.add K.one K.one) = _
  lib_ring

theorem r1 (a1 d1 a2 d2 : V) : r K a1 d1 a2 d2 1 = K.mul a1 a2 := rfl

/-- **The degree-4 recursion of the Rankin–Selberg traces.** -/
theorem rs_rec (a1 d1 a2 d2 : V) (k : Nat) :
    r K a1 d1 a2 d2 (k + 4)
      = K.add (K.add (K.add
          (K.mul (K.mul a1 a2) (r K a1 d1 a2 d2 (k + 3)))
          (K.neg (K.mul (K.add (K.add (K.mul d1 (K.mul a2 a2)) (K.mul d2 (K.mul a1 a1)))
            (K.neg (K.add (K.mul d1 d2) (K.mul d1 d2)))) (r K a1 d1 a2 d2 (k + 2)))))
          (K.mul (K.mul (K.mul a1 a2) (K.mul d1 d2)) (r K a1 d1 a2 d2 (k + 1))))
        (K.neg (K.mul (K.mul (K.mul d1 d1) (K.mul d2 d2)) (r K a1 d1 a2 d2 k))) :=
  prod_rec K a1 d1 a2 d2 (vseq K a1 d1) (vseq K a2 d2) (fun _ => rfl) (fun _ => rfl) k
end

end LibTlatRSSeq

#print axioms LibTlatRSSeq.prod_rec
#print axioms LibTlatRSSeq.r0
#print axioms LibTlatRSSeq.r1
#print axioms LibTlatRSSeq.rs_rec
