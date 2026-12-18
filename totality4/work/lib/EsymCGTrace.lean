/-
  lib/EsymCGTrace.lean — T46 shared library: the Hecke-eigenvalue form of Clebsch-Gordan read off the root lists:
    t_{m+n+1} t_{n+1} = t_{m+2n+1} + d t_{m+2n-1} + ... + d^n t_{m+1}     (t_k = tseq (al+be) (al be) k, d = al be)
  derived from the list-level permutation lib/EsymCGAll.cg_perm by taking e_1.
    ct              the right side, ct m 0 = t_{m+1}, ct m (n+1) = t_{m+2n+3} + d ct m n
    cgl_trace       e_1(cgl m n) = ct m n
    cg_trace        t_{m+n+1} t_{n+1} = ct m n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymCGPr

namespace LibEsymCGTrace
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymCGAll LibTlatUpClosed

section
variable {V : Type} (K : CRing V)
variable (al be : V)

/-- Σ_{t ≤ n} d^t t_{m+2n-2t+1}, by recursion on n. -/
def ct (m : Nat) : Nat → V
  | 0 => tseq K (K.add al be) (K.mul al be) (m + 1)
  | n + 1 => K.add (tseq K (K.add al be) (K.mul al be) (m + n + n + 2 + 1)) (K.mul (K.mul al be) (ct m n))

theorem cgl_trace (m : Nat) : ∀ n : Nat, esym K (cgl K al be m n) 1 = ct K al be m n
  | 0 => LibEsymProdTop.esym1_rts K al be m
  | n + 1 => by
    rw [LibEsymCGPr.cgl_e1 K al be n m, LibEsymProdTop.esym1_rts K al be, cgl_trace m n]
    rfl

/-- **Clebsch-Gordan for Hecke eigenvalues, from the root lists.** -/
theorem cg_trace (n m : Nat) :
    K.mul (tseq K (K.add al be) (K.mul al be) (m + n + 1)) (tseq K (K.add al be) (K.mul al be) (n + 1))
      = ct K al be m n := by
  rw [← LibEsymProdTop.esym1_rts K al be (m + n), ← LibEsymProdTop.esym1_rts K al be n, ← esym1_prod,
    cg_all K al be n m 1, cgl_trace K al be m n]
end

end LibEsymCGTrace

#print axioms LibEsymCGTrace.cgl_trace
#print axioms LibEsymCGTrace.cg_trace
