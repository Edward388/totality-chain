/-
  lib/TlatSymUp.lean — T46 shared library: the Sym^m trace sequence of lib/TlatSymTrace in terms of the data that
  the Hecke operator U_{p^k} actually produces (lib/TlatUpClosed) and of the companion matrix of lib/TlatMatPow.
    st_of_t    st(a, d, m, k) = t_{m+1}(2 t_{k+1} - a t_k, d^k)          (lib/TlatVseq.vseq_t)
    st_of_t'   st(a, d, m, k+1) = t_{m+1}(t_{k+2} - d t_k, d^{k+1})      (lib/TlatVseq.vseq_t')
    st_of_mat  st(a, d, m, k) = t_{m+1}(tr A^k, det A^k)                 (lib/TlatMatPow.mtrace, mdet)
    uq_coeff   U_{p^k} f = t_{k+1} f - t_k h for an eigen-pair           (lib/TlatUpClosed.uq_closed)
    st_of_uq   so the Sym^m trace is a polynomial in the two coefficients of U_{p^k} f and in d^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymSum
import lib.TlatMatPow

namespace LibTlatSymUp
open DetChain LibRing LibTlatUp2 LibTlatUpClosed LibTlatVseq LibTlatSymTrace

section
variable {V : Type} (K : CRing V)

/-- **The Sym^m trace through t.** -/
theorem st_of_t (a d : V) (m k : Nat) :
    st K a d m k
      = tseq K (K.add (K.mul (K.add K.one K.one) (tseq K a d (k + 1)))
          (K.neg (K.mul a (tseq K a d k)))) (LibTlatUpPow.pw K d k) (m + 1) := by
  show tseq K (vseq K a d k) (LibTlatUpPow.pw K d k) (m + 1) = _
  rw [vseq_t K a d k]

/-- **The same with the shifted form of the trace.** -/
theorem st_of_t' (a d : V) (m k : Nat) :
    st K a d m (k + 1)
      = tseq K (K.add (tseq K a d (k + 2)) (K.neg (K.mul d (tseq K a d k))))
          (LibTlatUpPow.pw K d (k + 1)) (m + 1) := by
  show tseq K (vseq K a d (k + 1)) (LibTlatUpPow.pw K d (k + 1)) (m + 1) = _
  rw [vseq_t' K a d k]

/-- **The Sym^m trace through the companion matrix.** -/
theorem st_of_mat (a d : V) (m k : Nat) :
    st K a d m k
      = tseq K (K.add (LibTlatMatPow.mp K a d k) (LibTlatMatPow.ms K a d k))
          (K.add (K.mul (LibTlatMatPow.mp K a d k) (LibTlatMatPow.ms K a d k))
            (K.neg (K.mul (LibTlatMatPow.mq K a d k) (LibTlatMatPow.mr K a d k)))) (m + 1) := by
  rw [LibTlatMatPow.mtrace K a d k, LibTlatMatPow.mdet K a d k]
  rfl

/-- **The coefficients of U_{p^k} on an eigen-pair.** -/
theorem uq_coeff (p : Nat) (f h : V × V → V) (a pc : V)
    (h1 : ∀ w, Uq K p f w = K.add (K.mul a (f w)) (K.neg (h w)))
    (h2 : ∀ w, Uq K p h w = K.mul pc (f w)) (k : Nat) (w : V × V) :
    Uq K (p ^ k) f w
      = K.add (K.mul (tseq K a pc (k + 1)) (f w)) (K.neg (K.mul (tseq K a pc k) (h w))) :=
  uq_closed K p f h a pc h1 h2 k w

/-- **The Sym^m trace from the two coefficients of U_{p^k}.** The same pair t_{k+1}, t_k that gives the action of
U_{p^k} on the eigen-pair also determines the trace of Sym^m at step k. -/
theorem st_of_uq (p : Nat) (f h : V × V → V) (a pc : V)
    (h1 : ∀ w, Uq K p f w = K.add (K.mul a (f w)) (K.neg (h w)))
    (h2 : ∀ w, Uq K p h w = K.mul pc (f w)) (m k : Nat) :
    (∀ w, Uq K (p ^ k) f w
        = K.add (K.mul (tseq K a pc (k + 1)) (f w)) (K.neg (K.mul (tseq K a pc k) (h w))))
      ∧ st K a pc m k
          = tseq K (K.add (K.mul (K.add K.one K.one) (tseq K a pc (k + 1)))
              (K.neg (K.mul a (tseq K a pc k)))) (LibTlatUpPow.pw K pc k) (m + 1) :=
  And.intro (fun w => uq_closed K p f h a pc h1 h2 k w) (st_of_t K a pc m k)
end

end LibTlatSymUp

#print axioms LibTlatSymUp.st_of_t
#print axioms LibTlatSymUp.st_of_t'
#print axioms LibTlatSymUp.st_of_mat
#print axioms LibTlatSymUp.uq_coeff
#print axioms LibTlatSymUp.st_of_uq
