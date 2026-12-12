/-
  lib/CircParseval.lean — T46 shared library, cycle 428 (G93): Parseval for circulant eigenvalues.

  Integral domain, ζ of order N, ζζ' = 1, c, d of period N, λ_k(c) = Σ_l c_l ζ^{kl}, λ'_k(d) = Σ_l d_l ζ'^{kl}:
    lam_parseval   Σ_k λ_k(c) λ'_k(d) = N Σ_m c_m d_m              (Parseval.parseval in terms of lam)
    tr_circ_T      tr (Circ(c) Circ(d)ᵀ) = N Σ_m c_m d_m              (FourierConv.shift_inv per row)
    eig_tr         Σ_k λ_k(c) λ'_k(d) = tr (Circ(c) Circ(d)ᵀ)
  Lean 4 core only, no axioms.
-/
import lib.Pow2

namespace LibCircParseval
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd LibDet LibCircDiag

variable {L : Type} (K : CRing L)

theorem tr_circ_T (N : Nat) (c d : Nat → L) (hc : ∀ m, c (m + N) = c m) (hd : ∀ m, d (m + N) = d m) :
    trace (toSemi K) N (mmul (toSemi K) N (circ c N) (LibMat.trans (circ d N)))
      = K.mul (castN K N) (sum (toSemi K) (fun m => K.mul (c m) (d m)) (rng N)) := by
  show sum (toSemi K) (fun i => sum (toSemi K) (fun l => K.mul (c (l + (N - i))) (d (l + (N - i)))) (rng N)) (rng N) = _
  rw [sum_ext (toSemi K) _ (fun _ => sum (toSemi K) (fun m => K.mul (c m) (d m)) (rng N)) (fun i =>
    LibFourierConv.shift_inv K N (fun m => K.mul (c m) (d m)) (fun m => by show K.mul (c (m + N)) (d (m + N)) = _; rw [hc, hd]) (N - i))]
  exact LibNewtonGen.sum_const K _ N

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hK h10 hz hzz in
/-- **Σ_k λ_k(c) λ'_k(d) = N Σ_m c_m d_m.** -/
theorem lam_parseval (c d : Nat → L) :
    sum (toSemi K) (fun k => K.mul (lam K c ζ N k) (lam K d ζ' N k)) (rng N)
      = K.mul (castN K N) (sum (toSemi K) (fun m => K.mul (c m) (d m)) (rng N)) :=
  LibParseval.parseval K hK h10 hz hzz c d

include hK h10 hz hzz in
/-- **Σ_k λ_k(c) λ'_k(d) = tr (Circ(c) Circ(d)ᵀ).** -/
theorem eig_tr (c d : Nat → L) (hc : ∀ m, c (m + N) = c m) (hd : ∀ m, d (m + N) = d m) :
    sum (toSemi K) (fun k => K.mul (lam K c ζ N k) (lam K d ζ' N k)) (rng N)
      = trace (toSemi K) N (mmul (toSemi K) N (circ c N) (LibMat.trans (circ d N))) := by
  rw [lam_parseval K hK h10 hz hzz c d, tr_circ_T K N c d hc hd]

end LibCircParseval

#print axioms LibCircParseval.tr_circ_T
#print axioms LibCircParseval.lam_parseval
#print axioms LibCircParseval.eig_tr
