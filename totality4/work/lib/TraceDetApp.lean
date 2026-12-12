/-
  lib/TraceDetApp.lean — T46 shared library, cycle 716 (G597, G598): RS and block versions of determination by traces.

    rs_trace_det    A (n×n), B (m×m) upper triangular, T' upper triangular, tr T'^i = tr A^i · tr B^i (i ≤ N), 1…N invertible ⇒ c_j(A⊗B) = c_j(T') (j ≤ N)
    dsum_trace_det  tr T'^i = tr A^i + tr B^i ⇒ c_j(A⊕B) = c_j(T')
  Lean 4 core only, no axioms.
-/
import lib.TraceDet
import lib.KronPowFlat

namespace LibTraceDetApp
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem rs_trace_det (n' m' n'' N : Nat) (A B T' : Nat → Nat → R)
    (hA : ∀ s t, t < s → A s t = K.zero) (hB : ∀ s t, t < s → B s t = K.zero) (hT' : ∀ s t, t < s → T' s t = K.zero)
    (htr : ∀ i, 1 ≤ i → i ≤ N → K.mul (LibMat.trace (LibSum.toSemi K) (n' + 1) (LibMat.mpow (LibSum.toSemi K) (n' + 1) A i))
        (LibMat.trace (LibSum.toSemi K) (m' + 1) (LibMat.mpow (LibSum.toSemi K) (m' + 1) B i))
      = LibMat.trace (LibSum.toSemi K) n'' (LibMat.mpow (LibSum.toSemi K) n'' T' i))
    (hinv : ∀ j, 1 ≤ j → j ≤ N → ∃ u, K.mul (castN K j) u = K.one) (j : Nat) (hj : j ≤ N) :
    LibCharPolyC.c K j ((m' + 1) * (n' + 1)) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A B)) = LibCharPolyC.c K j n'' T' :=
  LibTraceDet.trace_det K _ n'' N _ T' (LibKronCoef.kron_upper K m' A B hA hB) hT'
    (fun i h1 h2 => (LibKronPowFlat.tr_fl_pow K n' m' A B i).trans (htr i h1 h2)) hinv j hj j (Nat.le_refl j)

theorem dsum_trace_det (n m n'' N : Nat) (A B T' : Nat → Nat → R)
    (hA : ∀ s t, t < s → A s t = K.zero) (hB : ∀ s t, t < s → B s t = K.zero) (hT' : ∀ s t, t < s → T' s t = K.zero)
    (htr : ∀ i, 1 ≤ i → i ≤ N → K.add (LibMat.trace (LibSum.toSemi K) n (LibMat.mpow (LibSum.toSemi K) n A i))
        (LibMat.trace (LibSum.toSemi K) m (LibMat.mpow (LibSum.toSemi K) m B i))
      = LibMat.trace (LibSum.toSemi K) n'' (LibMat.mpow (LibSum.toSemi K) n'' T' i))
    (hinv : ∀ j, 1 ≤ j → j ≤ N → ∃ u, K.mul (castN K j) u = K.one) (j : Nat) (hj : j ≤ N) :
    LibCharPolyC.c K j (n + m) (LibEulerSum.dsum K A B n) = LibCharPolyC.c K j n'' T' :=
  LibTraceDet.trace_det K _ n'' N _ T' (LibDsumCoefAll.dsum_upper K n A B hA hB) hT'
    (fun i h1 h2 => (LibDsumPow.tr_dsum_pow K A B n m i).trans (htr i h1 h2)) hinv j hj j (Nat.le_refl j)

end LibTraceDetApp

#print axioms LibTraceDetApp.rs_trace_det
#print axioms LibTraceDetApp.dsum_trace_det
