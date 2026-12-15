/-
  lib/TlatSymGen.lean — T46 shared library: the trace of the m-th symmetric power at step k, for every m, and the
  check that the Sym² and Sym³ sequences of lib/TlatSym2Seq, lib/TlatSym3Seq are its cases m = 2, 3.
  For roots α, β of x² − a x + d the parameters of A^k are α^k, β^k, with sum v_k and product d^k, so
    sym_trace_gen   h_m(α^k, β^k) = t_{m+1}(v_k, d^k)        (lib/TlatSymFun.tseq_h at α^k, β^k)
    sym2_as_t       w_k = v_k² − d^k = t_3(v_k, d^k)          (lib/TlatSym2Seq)
    sym3_as_t       u_k = v_k³ − 2 d^k v_k = t_4(v_k, d^k)    (lib/TlatSym3Seq)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSym3Fac
import lib.TlatVseq2

namespace LibTlatSymGen
open DetChain LibRing LibTlatUpClosed LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- **The trace of the m-th symmetric power at step k.** -/
theorem sym_trace_gen (al be : V) (k m : Nat) :
    LibTlatSymFun.hsum K (LibTlatUpPow.pw K al k) (LibTlatUpPow.pw K be k) m
      = tseq K (vseq K (K.add al be) (K.mul al be) k) (LibTlatUpPow.pw K (K.mul al be) k) (m + 1) := by
  have h := LibTlatSymFun.tseq_h K (LibTlatUpPow.pw K al k) (LibTlatUpPow.pw K be k) m
  have hs : K.add (LibTlatUpPow.pw K al k) (LibTlatUpPow.pw K be k)
      = vseq K (K.add al be) (K.mul al be) k := (LibTlatSymFun.vseq_pow K al be k).symm
  have hp : K.mul (LibTlatUpPow.pw K al k) (LibTlatUpPow.pw K be k) = LibTlatUpPow.pw K (K.mul al be) k :=
    LibTlatSymFun.pw_norm K al be k
  rw [hs, hp] at h
  exact h.symm

/-- **The Sym² sequence is the case m = 2:** w_k = v_k² − d^k. -/
theorem sym2_as_t (a d : V) (k : Nat) :
    LibTlatSym2Seq.w K a d k = K.add (K.mul (vseq K a d k) (vseq K a d k)) (K.neg (LibTlatUpPow.pw K d k)) := by
  have e : 2 * k = k + k := by lib_nat
  have hd := LibTlatVseq2.vseq_double K a d k
  show K.add (vseq K a d (2 * k)) (LibTlatUpPow.pw K d k) = _
  rw [e, hd]
  show K.add (K.add (K.mul (vseq K a d k) (vseq K a d k))
      (K.neg (K.mul (K.add K.one K.one) (LibTlatUpPow.pw K d k)))) (LibTlatUpPow.pw K d k) = _
  lib_ring

/-- **t_3 at (v_k, d^k)** is the same thing. -/
theorem sym2_as_t3 (a d : V) (k : Nat) :
    LibTlatSym2Seq.w K a d k = tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) 3 := by
  rw [sym2_as_t K a d k]
  show _ = K.add (K.mul (vseq K a d k) (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) 2))
    (K.neg (K.mul (LibTlatUpPow.pw K d k) (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) 1)))
  show _ = K.add (K.mul (vseq K a d k) (K.add (K.mul (vseq K a d k) K.one)
      (K.neg (K.mul (LibTlatUpPow.pw K d k) K.zero)))) (K.neg (K.mul (LibTlatUpPow.pw K d k) K.one))
  lib_ring

/-- **The Sym³ sequence is the case m = 3:** u_k = v_k³ − 2 d^k v_k. -/
theorem sym3_as_t (a d : V) (k : Nat) :
    LibTlatSym3Seq.u K a d k
      = K.add (K.mul (vseq K a d k) (K.mul (vseq K a d k) (vseq K a d k)))
        (K.neg (K.mul (K.add K.one K.one) (K.mul (LibTlatUpPow.pw K d k) (vseq K a d k)))) := by
  have e : 3 * k = k * 3 := by lib_nat
  have hc : vseq K a d (k * 3) = vseq K (vseq K a d k) (LibTlatUpPow.pw K d k) 3 :=
    LibTlatVcomp.vseq_comp K a d k 3
  have h3 := LibTlatSym3Fac.vseq3_val K (vseq K a d k) (LibTlatUpPow.pw K d k)
  show K.add (vseq K a d (3 * k)) (K.mul (LibTlatUpPow.pw K d k) (vseq K a d k)) = _
  rw [e, hc, h3]
  lib_ring

/-- **t_4 at (v_k, d^k)** is the same thing. -/
theorem sym3_as_t4 (a d : V) (k : Nat) :
    LibTlatSym3Seq.u K a d k = tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) 4 := by
  rw [sym3_as_t K a d k]
  show _ = K.add (K.mul (vseq K a d k) (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) 3))
    (K.neg (K.mul (LibTlatUpPow.pw K d k) (tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) 2)))
  show _ = K.add (K.mul (vseq K a d k) (K.add (K.mul (vseq K a d k)
        (K.add (K.mul (vseq K a d k) K.one) (K.neg (K.mul (LibTlatUpPow.pw K d k) K.zero))))
      (K.neg (K.mul (LibTlatUpPow.pw K d k) K.one))))
    (K.neg (K.mul (LibTlatUpPow.pw K d k) (K.add (K.mul (vseq K a d k) K.one)
      (K.neg (K.mul (LibTlatUpPow.pw K d k) K.zero)))))
  lib_ring
end

end LibTlatSymGen

#print axioms LibTlatSymGen.sym_trace_gen
#print axioms LibTlatSymGen.sym2_as_t
#print axioms LibTlatSymGen.sym2_as_t3
#print axioms LibTlatSymGen.sym3_as_t
#print axioms LibTlatSymGen.sym3_as_t4
