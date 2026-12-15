/-
  lib/TlatSymTrace.lean — T46 shared library: the Sym^m trace sequence of a degree-2 parameter, for every m, with
  its index composition and its twisting law; the Sym² and Sym³ sequences of lib/TlatSym2Seq, lib/TlatSym3Seq are
  the cases m = 2, 3 (lib/TlatSymGen).
    st a d m k = t_{m+1}(v_k, d^k)        the trace of Sym^m at step k (lib/TlatSymGen.sym_trace_gen)
    st_w, st_u   st a d 2 = w, st a d 3 = u
    st_comp      st a d m (n k) = st v_n d^n m k
    st_twist     st (c a) (c² d) m k = (c^k)^m · st a d m k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymComp

namespace LibTlatSymTrace
open DetChain LibRing LibTlatUpClosed LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- The trace of Sym^m at step k. -/
def st (a d : V) (m k : Nat) : V := tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) (m + 1)

/-- **m = 2 is the Sym² sequence.** -/
theorem st_w (a d : V) (k : Nat) : st K a d 2 k = LibTlatSym2Seq.w K a d k :=
  (LibTlatSymGen.sym2_as_t3 K a d k).symm

/-- **m = 3 is the Sym³ sequence.** -/
theorem st_u (a d : V) (k : Nat) : st K a d 3 k = LibTlatSym3Seq.u K a d k :=
  (LibTlatSymGen.sym3_as_t4 K a d k).symm

/-- **Composition in the index.** -/
theorem st_comp (a d : V) (m n k : Nat) :
    st K a d m (n * k) = st K (vseq K a d n) (LibTlatUpPow.pw K d n) m k := by
  show tseq K (vseq K a d (n * k)) (LibTlatUpPow.pw K d (n * k)) (m + 1) = _
  rw [LibTlatVcomp.vseq_comp K a d n k, ← LibTlatSymComp.pw_comp K d n k]
  rfl

/-- **Twisting by a scalar.** -/
theorem st_twist (a d c : V) (m k : Nat) :
    st K (K.mul c a) (K.mul (K.mul c c) d) m k
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K c k) m) (st K a d m k) := by
  have hv : vseq K (K.mul c a) (K.mul (K.mul c c) d) k = K.mul (LibTlatUpPow.pw K c k) (vseq K a d k) :=
    LibTlatSymTwist.v_scale K a d c k
  have hd : LibTlatUpPow.pw K (K.mul (K.mul c c) d) k
      = K.mul (K.mul (LibTlatUpPow.pw K c k) (LibTlatUpPow.pw K c k)) (LibTlatUpPow.pw K d k) := by
    rw [LibTlatUpPowMix.pw_mul K (K.mul c c) d k, LibTlatSymTwist.pw_sq K c k]
  show tseq K (vseq K (K.mul c a) (K.mul (K.mul c c) d) k)
      (LibTlatUpPow.pw K (K.mul (K.mul c c) d) k) (m + 1) = _
  rw [hv, hd]
  exact (LibTlatTseqId.tseq_scale K (vseq K a d k) (LibTlatUpPow.pw K d k) (LibTlatUpPow.pw K c k) m).1
end

end LibTlatSymTrace

#print axioms LibTlatSymTrace.st_w
#print axioms LibTlatSymTrace.st_u
#print axioms LibTlatSymTrace.st_comp
#print axioms LibTlatSymTrace.st_twist
