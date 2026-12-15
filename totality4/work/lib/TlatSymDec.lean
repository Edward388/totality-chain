/-
  lib/TlatSymDec.lean — T46 shared library: the classical factorisations of Euler factors built from one degree-2
  parameter (α, β roots of x² − a x + d, a = α + β, d = α β; lib/TlatSymL), as polynomial identities over any
  commutative ring.
    twist_factor   (1 − dαy)(1 − dβy) = 1 − a d y + d³y²                      (the standard factor twisted by d)
    rs_self        the tensor square, Π over α², αβ, αβ, β²
                     = (1 − dy)(1 − (a² − d)y + d(a² − d)y² − d³y³)           (ζ-factor times the Sym² factor)
    sym2_std       the product over the six α^iβ^j with i + j = 3 counted as Sym² ⊗ standard
                     = (1 − a d y + d³y²) · (Sym³ factor)                      (Sym² ⊗ std = Sym³ ⊕ std ⊗ det)
    sym2_trace_v   α² + αβ + β² = v_2 + d, with v_2 = a² − 2d                  (lib/TlatVseq)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymL
import lib.TlatVseq

namespace LibTlatSymDec
open DetChain LibRing LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- **The standard factor twisted by d.** -/
theorem twist_factor (al be a d y : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    K.mul (K.add K.one (K.neg (K.mul (K.mul d al) y))) (K.add K.one (K.neg (K.mul (K.mul d be) y)))
      = K.add (K.add K.one (K.neg (K.mul (K.mul a d) y))) (K.mul (K.mul d (K.mul d d)) (K.mul y y)) := by
  rw [ha, hd]; lib_ring

/-- **Tensor square:** the ζ-factor times the Sym² factor. -/
theorem rs_self (al be a d y : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    K.mul (K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul al al) y)))
          (K.add K.one (K.neg (K.mul (K.mul al be) y))))
        (K.add K.one (K.neg (K.mul (K.mul al be) y))))
      (K.add K.one (K.neg (K.mul (K.mul be be) y)))
      = K.mul (K.add K.one (K.neg (K.mul d y)))
        (K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul a a) (K.neg d)) y)))
          (K.mul (K.mul d (K.add (K.mul a a) (K.neg d))) (K.mul y y)))
          (K.neg (K.mul (K.mul d (K.mul d d)) (K.mul y (K.mul y y))))) := by
  rw [ha, hd]; lib_ring

/-- **Sym² ⊗ standard = Sym³ ⊕ standard ⊗ det.** -/
theorem sym2_std (al be a d y : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    K.mul (K.mul (K.mul (K.mul (K.mul
          (K.add K.one (K.neg (K.mul (K.mul (K.mul al al) al) y)))
          (K.add K.one (K.neg (K.mul (K.mul (K.mul al al) be) y))))
          (K.add K.one (K.neg (K.mul (K.mul (K.mul al al) be) y))))
          (K.add K.one (K.neg (K.mul (K.mul (K.mul al be) be) y))))
          (K.add K.one (K.neg (K.mul (K.mul (K.mul al be) be) y))))
        (K.add K.one (K.neg (K.mul (K.mul (K.mul be be) be) y)))
      = K.mul (K.add (K.add K.one (K.neg (K.mul (K.mul a d) y))) (K.mul (K.mul d (K.mul d d)) (K.mul y y)))
        (K.add (K.add (K.add (K.add K.one
          (K.neg (K.mul (K.mul a (K.add (K.mul a a) (K.neg (K.add d d)))) y)))
          (K.mul (K.mul (K.mul d (K.add (K.mul a a) (K.neg d))) (K.add (K.mul a a) (K.neg (K.add d d)))) (K.mul y y)))
          (K.neg (K.mul (K.mul (K.mul (K.mul d (K.mul d d)) a) (K.add (K.mul a a) (K.neg (K.add d d))))
            (K.mul y (K.mul y y)))))
        (K.mul (K.mul (K.mul d (K.mul d d)) (K.mul d (K.mul d d))) (K.mul (K.mul y y) (K.mul y y)))) := by
  rw [ha, hd]; lib_ring

/-- **The Sym² trace through v_2.** -/
theorem sym2_trace_v (al be a d : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    K.add (K.add (K.mul al al) (K.mul al be)) (K.mul be be) = K.add (vseq K a d 2) d := by
  show _ = K.add (K.add (K.mul a (vseq K a d 1)) (K.neg (K.mul d (vseq K a d 0)))) d
  show _ = K.add (K.add (K.mul a a) (K.neg (K.mul d (K.add K.one K.one)))) d
  rw [ha, hd]; lib_ring
end

end LibTlatSymDec

#print axioms LibTlatSymDec.twist_factor
#print axioms LibTlatSymDec.rs_self
#print axioms LibTlatSymDec.sym2_std
#print axioms LibTlatSymDec.sym2_trace_v
