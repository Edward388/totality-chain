/-
  lib/TlatSymInit.lean — T46 shared library: closed forms in a, d for the initial values that the generating-function
  identities of lib/TlatGenFun3, lib/TlatGenFun4 and lib/TlatSym3Fac refer to (w_0…w_2, u_0…u_3, r_0…r_3).
    vseq2_val   v_2 = a² − 2d
    w2_val      w_2 = (a² − 2d)² − d²
    u2_val      u_2 = v_2³ − 2d²v_2,  with v_2 = a² − 2d
    u3_val      u_3 = v_3³ − 2d³v_3,  with v_3 = a³ − 3ad
    r2_val      r_2 = (a₁² − 2d₁)(a₂² − 2d₂)
    r3_val      r_3 = (a₁³ − 3a₁d₁)(a₂³ − 3a₂d₂)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymTwist

namespace LibTlatSymInit
open DetChain LibRing LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- **v_2 = a² − 2d.** -/
theorem vseq2_val (a d : V) : vseq K a d 2 = K.add (K.mul a a) (K.neg (K.add d d)) := by
  show K.add (K.mul a (vseq K a d 1)) (K.neg (K.mul d (vseq K a d 0))) = _
  show K.add (K.mul a a) (K.neg (K.mul d (K.add K.one K.one))) = _
  lib_ring

/-- **w_2 = (a² − 2d)² − d².** -/
theorem w2_val (a d : V) :
    LibTlatSym2Seq.w K a d 2
      = K.add (K.mul (K.add (K.mul a a) (K.neg (K.add d d))) (K.add (K.mul a a) (K.neg (K.add d d))))
        (K.neg (K.mul d d)) := by
  rw [LibTlatSymGen.sym2_as_t K a d 2, vseq2_val K a d]
  show K.add (K.mul (K.add (K.mul a a) (K.neg (K.add d d))) (K.add (K.mul a a) (K.neg (K.add d d))))
      (K.neg (K.mul (K.mul K.one d) d)) = _
  lib_ring

/-- **u_2 = v_2³ − 2 d² v_2.** -/
theorem u2_val (a d : V) :
    LibTlatSym3Seq.u K a d 2
      = K.add (K.mul (K.add (K.mul a a) (K.neg (K.add d d)))
          (K.mul (K.add (K.mul a a) (K.neg (K.add d d))) (K.add (K.mul a a) (K.neg (K.add d d)))))
        (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul d d) (K.add (K.mul a a) (K.neg (K.add d d)))))) := by
  rw [LibTlatSymGen.sym3_as_t K a d 2, vseq2_val K a d]
  show K.add (K.mul (K.add (K.mul a a) (K.neg (K.add d d)))
        (K.mul (K.add (K.mul a a) (K.neg (K.add d d))) (K.add (K.mul a a) (K.neg (K.add d d)))))
      (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul K.one d) d)
        (K.add (K.mul a a) (K.neg (K.add d d)))))) = _
  lib_ring

/-- **u_3 = v_3³ − 2 d³ v_3.** -/
theorem u3_val (a d : V) :
    LibTlatSym3Seq.u K a d 3
      = K.add (K.mul (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a d))))
          (K.mul (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a d))))
            (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a d))))))
        (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul d (K.mul d d))
          (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a d))))))) := by
  rw [LibTlatSymGen.sym3_as_t K a d 3, LibTlatSym3Fac.vseq3_val K a d]
  show K.add (K.mul (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a d))))
        (K.mul (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a d))))
          (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a d))))))
      (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.mul K.one d) d) d)
        (K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a d))))))) = _
  lib_ring

/-- **r_2 = (a₁² − 2d₁)(a₂² − 2d₂).** -/
theorem r2_val (a1 d1 a2 d2 : V) :
    LibTlatRSSeq.r K a1 d1 a2 d2 2
      = K.mul (K.add (K.mul a1 a1) (K.neg (K.add d1 d1))) (K.add (K.mul a2 a2) (K.neg (K.add d2 d2))) := by
  show K.mul (vseq K a1 d1 2) (vseq K a2 d2 2) = _
  rw [vseq2_val K a1 d1, vseq2_val K a2 d2]

/-- **r_3 = (a₁³ − 3a₁d₁)(a₂³ − 3a₂d₂).** -/
theorem r3_val (a1 d1 a2 d2 : V) :
    LibTlatRSSeq.r K a1 d1 a2 d2 3
      = K.mul (K.add (K.mul a1 (K.mul a1 a1)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a1 d1))))
        (K.add (K.mul a2 (K.mul a2 a2)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a2 d2)))) := by
  show K.mul (vseq K a1 d1 3) (vseq K a2 d2 3) = _
  rw [LibTlatSym3Fac.vseq3_val K a1 d1, LibTlatSym3Fac.vseq3_val K a2 d2]
end

end LibTlatSymInit

#print axioms LibTlatSymInit.vseq2_val
#print axioms LibTlatSymInit.w2_val
#print axioms LibTlatSymInit.u2_val
#print axioms LibTlatSymInit.u3_val
#print axioms LibTlatSymInit.r2_val
#print axioms LibTlatSymInit.r3_val
