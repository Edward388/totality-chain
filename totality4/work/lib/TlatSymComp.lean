/-
  lib/TlatSymComp.lean — T46 shared library: composition in the index for the symmetric-power and Rankin–Selberg
  sequences. Since the parameters of A^n are the roots of x² − v_n x + d^n (lib/TlatVcomp.vseq_comp), each sequence
  at index n k is the same sequence at index k for the composed parameter.
    pw_comp   (d^n)^k = d^{n k}
    w_comp    w_{n k}(a, d) = w_k(v_n, d^n)            (lib/TlatSym2Seq)
    u_comp    u_{n k}(a, d) = u_k(v_n, d^n)            (lib/TlatSym3Seq)
    r_comp    r_{n k}(a₁, d₁, a₂, d₂) = r_k(v_n^{(1)}, d₁^n, v_n^{(2)}, d₂^n)   (lib/TlatRSSeq)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymInit

namespace LibTlatSymComp
open DetChain LibRing LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- **(d^n)^k = d^{n k}.** -/
theorem pw_comp (d : V) (n : Nat) : ∀ k,
    LibTlatUpPow.pw K (LibTlatUpPow.pw K d n) k = LibTlatUpPow.pw K d (n * k)
  | 0 => rfl
  | k + 1 => by
    have e : n * (k + 1) = n * k + n := by lib_nat
    show K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K d n) k) (LibTlatUpPow.pw K d n) = _
    rw [pw_comp d n k, e, LibTlatUpPowMix.pw_add K d (n * k) n]

/-- **The Sym² sequence in a composed index.** -/
theorem w_comp (a d : V) (n k : Nat) :
    LibTlatSym2Seq.w K a d (n * k)
      = LibTlatSym2Seq.w K (vseq K a d n) (LibTlatUpPow.pw K d n) k := by
  rw [LibTlatSymGen.sym2_as_t K a d (n * k),
    LibTlatSymGen.sym2_as_t K (vseq K a d n) (LibTlatUpPow.pw K d n) k,
    LibTlatVcomp.vseq_comp K a d n k, pw_comp K d n k]

/-- **The Sym³ sequence in a composed index.** -/
theorem u_comp (a d : V) (n k : Nat) :
    LibTlatSym3Seq.u K a d (n * k)
      = LibTlatSym3Seq.u K (vseq K a d n) (LibTlatUpPow.pw K d n) k := by
  rw [LibTlatSymGen.sym3_as_t K a d (n * k),
    LibTlatSymGen.sym3_as_t K (vseq K a d n) (LibTlatUpPow.pw K d n) k,
    LibTlatVcomp.vseq_comp K a d n k, pw_comp K d n k]

/-- **The Rankin–Selberg sequence in a composed index.** -/
theorem r_comp (a1 d1 a2 d2 : V) (n k : Nat) :
    LibTlatRSSeq.r K a1 d1 a2 d2 (n * k)
      = LibTlatRSSeq.r K (vseq K a1 d1 n) (LibTlatUpPow.pw K d1 n) (vseq K a2 d2 n) (LibTlatUpPow.pw K d2 n) k := by
  show K.mul (vseq K a1 d1 (n * k)) (vseq K a2 d2 (n * k))
    = K.mul (vseq K (vseq K a1 d1 n) (LibTlatUpPow.pw K d1 n) k)
      (vseq K (vseq K a2 d2 n) (LibTlatUpPow.pw K d2 n) k)
  rw [LibTlatVcomp.vseq_comp K a1 d1 n k, LibTlatVcomp.vseq_comp K a2 d2 n k]
end

end LibTlatSymComp

#print axioms LibTlatSymComp.pw_comp
#print axioms LibTlatSymComp.w_comp
#print axioms LibTlatSymComp.u_comp
#print axioms LibTlatSymComp.r_comp
