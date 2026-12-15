/-
  lib/TlatSym2Seq.lean — T46 shared library: the eigenvalue sequence of the second symmetric power.
  For t, v of x² − a x + d (lib/TlatUpClosed, lib/TlatVseq), the k-th trace of Sym² is
    w_k = v_{2k} + d^k   ( = α^{2k} + (αβ)^k + β^{2k}, lib/TlatSymFun ),
  and it satisfies the degree-3 recursion whose characteristic polynomial is the Sym² Euler factor of lib/TlatSymL
  reversed, (x² − v_2 x + d²)(x − d):
    vseq_even_rec   v_{2k+4} = v_2 v_{2k+2} − d² v_{2k}
    w0, w1          w_0 = 3, w_1 = a² − d                   (the trace of Sym² at k = 0, 1)
    sym2_rec        w_{k+3} = (a² − d) w_{k+2} − d(a² − d) w_{k+1} + d³ w_k
    sym2_root       α^{2k} + (αβ)^k + β^{2k} = w_k          (through lib/TlatSymFun.vseq_pow)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatVDvd
import lib.TlatSymFun

namespace LibTlatSym2Seq
open DetChain LibRing LibTlatUpClosed LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- **The even-index recursion of v.** -/
theorem vseq_even_rec (a d : V) (k : Nat) :
    vseq K a d (2 * k + 4) = K.add (K.mul (vseq K a d 2) (vseq K a d (2 * k + 2)))
      (K.neg (K.mul (K.mul d d) (vseq K a d (2 * k)))) :=
  LibTlatVDvd.vseq_step2 K a d (2 * k)

/-- The k-th trace of Sym²: v_{2k} + d^k. -/
def w (a d : V) (k : Nat) : V := K.add (vseq K a d (2 * k)) (LibTlatUpPow.pw K d k)

theorem w0 (a d : V) : w K a d 0 = K.add (K.add K.one K.one) K.one := by
  show K.add (K.add K.one K.one) K.one = _
  rfl

theorem w1 (a d : V) : w K a d 1 = K.add (K.mul a a) (K.neg d) := by
  show K.add (vseq K a d 2) (K.mul K.one d) = _
  show K.add (K.add (K.mul a (vseq K a d 1)) (K.neg (K.mul d (vseq K a d 0)))) (K.mul K.one d) = _
  show K.add (K.add (K.mul a a) (K.neg (K.mul d (K.add K.one K.one)))) (K.mul K.one d) = _
  lib_ring

/-- **The degree-3 recursion of the Sym² traces.** -/
theorem sym2_rec (a d : V) (k : Nat) :
    w K a d (k + 3) = K.add (K.add (K.mul (K.add (K.mul a a) (K.neg d)) (w K a d (k + 2)))
        (K.neg (K.mul (K.mul d (K.add (K.mul a a) (K.neg d))) (w K a d (k + 1)))))
      (K.mul (K.mul d (K.mul d d)) (w K a d k)) := by
  have e3 : 2 * (k + 3) = 2 * (k + 1) + 4 := by lib_nat
  have e2 : 2 * (k + 2) = 2 * (k + 1) + 2 := by lib_nat
  have e1 : 2 * (k + 1) + 2 = 2 * k + 4 := by lib_nat
  have e0 : 2 * (k + 1) = 2 * k + 2 := by lib_nat
  have h2 : vseq K a d (2 * (k + 3)) = K.add (K.mul (vseq K a d 2) (vseq K a d (2 * (k + 2))))
      (K.neg (K.mul (K.mul d d) (vseq K a d (2 * (k + 1))))) := by
    rw [e3, e2]; exact vseq_even_rec K a d (k + 1)
  have h1 : vseq K a d (2 * (k + 2)) = K.add (K.mul (vseq K a d 2) (vseq K a d (2 * (k + 1))))
      (K.neg (K.mul (K.mul d d) (vseq K a d (2 * k)))) := by
    rw [e2, e1, e0]; exact vseq_even_rec K a d k
  have hv : vseq K a d 2 = K.add (K.mul a a) (K.neg (K.add d d)) := by
    show K.add (K.mul a (vseq K a d 1)) (K.neg (K.mul d (vseq K a d 0))) = _
    show K.add (K.mul a a) (K.neg (K.mul d (K.add K.one K.one))) = _
    lib_ring
  have p3 : LibTlatUpPow.pw K d (k + 3) = K.mul (LibTlatUpPow.pw K d k) (K.mul d (K.mul d d)) := by
    have := LibTlatUpPowMix.pw_add K d k 3
    refine this.trans ?_
    show K.mul (LibTlatUpPow.pw K d k) (K.mul (K.mul (K.mul K.one d) d) d) = _
    lib_ring
  have p2 : LibTlatUpPow.pw K d (k + 2) = K.mul (LibTlatUpPow.pw K d k) (K.mul d d) := by
    have := LibTlatUpPowMix.pw_add K d k 2
    refine this.trans ?_
    show K.mul (LibTlatUpPow.pw K d k) (K.mul (K.mul K.one d) d) = _
    lib_ring
  have p1 : LibTlatUpPow.pw K d (k + 1) = K.mul (LibTlatUpPow.pw K d k) d := by
    have := LibTlatUpPowMix.pw_add K d k 1
    refine this.trans ?_
    show K.mul (LibTlatUpPow.pw K d k) (K.mul K.one d) = _
    lib_ring
  show K.add (vseq K a d (2 * (k + 3))) (LibTlatUpPow.pw K d (k + 3))
    = K.add (K.add (K.mul (K.add (K.mul a a) (K.neg d))
        (K.add (vseq K a d (2 * (k + 2))) (LibTlatUpPow.pw K d (k + 2))))
      (K.neg (K.mul (K.mul d (K.add (K.mul a a) (K.neg d)))
        (K.add (vseq K a d (2 * (k + 1))) (LibTlatUpPow.pw K d (k + 1))))))
      (K.mul (K.mul d (K.mul d d)) (K.add (vseq K a d (2 * k)) (LibTlatUpPow.pw K d k)))
  rw [h2, h1, hv, p3, p2, p1]
  lib_ring

/-- **The root form:** α^{2k} + (αβ)^k + β^{2k} = w_k. -/
theorem sym2_root (al be : V) (k : Nat) :
    K.add (K.add (LibTlatUpPow.pw K (K.mul al al) k) (LibTlatUpPow.pw K (K.mul al be) k))
        (LibTlatUpPow.pw K (K.mul be be) k)
      = w K (K.add al be) (K.mul al be) k := by
  have hv : vseq K (K.add al be) (K.mul al be) (2 * k)
      = K.add (LibTlatUpPow.pw K al (2 * k)) (LibTlatUpPow.pw K be (2 * k)) :=
    LibTlatSymFun.vseq_pow K al be (2 * k)
  have ha : LibTlatUpPow.pw K al (2 * k) = LibTlatUpPow.pw K (K.mul al al) k := by
    have e : 2 * k = k + k := by lib_nat
    rw [e, LibTlatUpPowMix.pw_add K al k k, LibTlatUpPowMix.pw_mul K al al k]
  have hb : LibTlatUpPow.pw K be (2 * k) = LibTlatUpPow.pw K (K.mul be be) k := by
    have e : 2 * k = k + k := by lib_nat
    rw [e, LibTlatUpPowMix.pw_add K be k k, LibTlatUpPowMix.pw_mul K be be k]
  show _ = K.add (vseq K (K.add al be) (K.mul al be) (2 * k)) (LibTlatUpPow.pw K (K.mul al be) k)
  rw [hv, ha, hb]
  lib_ring
end

end LibTlatSym2Seq

#print axioms LibTlatSym2Seq.vseq_even_rec
#print axioms LibTlatSym2Seq.w0
#print axioms LibTlatSym2Seq.w1
#print axioms LibTlatSym2Seq.sym2_rec
#print axioms LibTlatSym2Seq.sym2_root
