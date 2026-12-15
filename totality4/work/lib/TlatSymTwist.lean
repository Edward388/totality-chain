/-
  lib/TlatSymTwist.lean — T46 shared library: twisting the parameter by a scalar. Replacing (a, d) by (c a, c² d)
  (lib/TlatVDvd.vseq_scale) multiplies v_k by c^k, and the Sym², Sym³ and Rankin–Selberg sequences of
  lib/TlatSym2Seq, lib/TlatSym3Seq, lib/TlatRSSeq by c^{2k}, c^{3k} and (c₁c₂)^k.
    pw_sq      (c²)^k = c^k c^k
    v_scale    v_k(c a, c² d) = c^k v_k(a, d)
    w_scale    w_k(c a, c² d) = c^k c^k w_k(a, d)
    u_scale    u_k(c a, c² d) = c^k c^k c^k u_k(a, d)
    r_scale    r_k with both parameters twisted = (c₁c₂)^k r_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymGen
import lib.TlatRSSeq

namespace LibTlatSymTwist
open DetChain LibRing LibTlatUpClosed LibTlatVseq

section
variable {V : Type} (K : CRing V)

theorem pw_sq (c : V) (k : Nat) :
    LibTlatUpPow.pw K (K.mul c c) k = K.mul (LibTlatUpPow.pw K c k) (LibTlatUpPow.pw K c k) :=
  LibTlatUpPowMix.pw_mul K c c k

/-- **v under the twist.** -/
theorem v_scale (a d c : V) (k : Nat) :
    vseq K (K.mul c a) (K.mul (K.mul c c) d) k = K.mul (LibTlatUpPow.pw K c k) (vseq K a d k) :=
  (LibTlatVDvd.vseq_scale K a d c k).1

/-- **The Sym² sequence under the twist.** -/
theorem w_scale (a d c : V) (k : Nat) :
    LibTlatSym2Seq.w K (K.mul c a) (K.mul (K.mul c c) d) k
      = K.mul (K.mul (LibTlatUpPow.pw K c k) (LibTlatUpPow.pw K c k)) (LibTlatSym2Seq.w K a d k) := by
  rw [LibTlatSymGen.sym2_as_t K (K.mul c a) (K.mul (K.mul c c) d) k, LibTlatSymGen.sym2_as_t K a d k,
    v_scale K a d c k, LibTlatUpPowMix.pw_mul K (K.mul c c) d k, pw_sq K c k]
  lib_ring

/-- **The Sym³ sequence under the twist.** -/
theorem u_scale (a d c : V) (k : Nat) :
    LibTlatSym3Seq.u K (K.mul c a) (K.mul (K.mul c c) d) k
      = K.mul (K.mul (K.mul (LibTlatUpPow.pw K c k) (LibTlatUpPow.pw K c k)) (LibTlatUpPow.pw K c k))
        (LibTlatSym3Seq.u K a d k) := by
  rw [LibTlatSymGen.sym3_as_t K (K.mul c a) (K.mul (K.mul c c) d) k, LibTlatSymGen.sym3_as_t K a d k,
    v_scale K a d c k, LibTlatUpPowMix.pw_mul K (K.mul c c) d k, pw_sq K c k]
  lib_ring

/-- **The Rankin–Selberg sequence under twists of both parameters.** -/
theorem r_scale (a1 d1 a2 d2 c1 c2 : V) (k : Nat) :
    LibTlatRSSeq.r K (K.mul c1 a1) (K.mul (K.mul c1 c1) d1) (K.mul c2 a2) (K.mul (K.mul c2 c2) d2) k
      = K.mul (LibTlatUpPow.pw K (K.mul c1 c2) k) (LibTlatRSSeq.r K a1 d1 a2 d2 k) := by
  show K.mul (vseq K (K.mul c1 a1) (K.mul (K.mul c1 c1) d1) k)
      (vseq K (K.mul c2 a2) (K.mul (K.mul c2 c2) d2) k)
    = K.mul (LibTlatUpPow.pw K (K.mul c1 c2) k) (K.mul (vseq K a1 d1 k) (vseq K a2 d2 k))
  rw [v_scale K a1 d1 c1 k, v_scale K a2 d2 c2 k, LibTlatUpPowMix.pw_mul K c1 c2 k]
  lib_ring
end

end LibTlatSymTwist

#print axioms LibTlatSymTwist.pw_sq
#print axioms LibTlatSymTwist.v_scale
#print axioms LibTlatSymTwist.w_scale
#print axioms LibTlatSymTwist.u_scale
#print axioms LibTlatSymTwist.r_scale
