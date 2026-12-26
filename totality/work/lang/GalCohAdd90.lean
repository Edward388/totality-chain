/-
  lang/GalCohAdd90 — LGL Shimura step, piece E4 (additive Hilbert 90 through the resolvent, for the cyclic Frobenius
  group of F_(q^N)/F_q). Let F be a ring endomorphism and c_m(j) = m + F m + ⋯ + F^(j−1) m the additive cocycle of
  lang/GalCohFrob. For θ put b_N = Σ_(j<N) c_m(j) F^j θ (ares) and t_N = Σ_(j<N) F^(j+1) θ (tS). Then
      F(b_N) = b_N + c_m(N) F^N θ − m t_N                                  (ares_F)
  so if the trace c_m(N) = Tr(m) is 0 and t_N = Tr(θ) = 1 (θ of trace one, which exists for a separable extension),
  F b = b − m, i.e. m = b − F b is a coboundary (add90): H^1(Z/N, L) = 0 without assuming N invertible
  (compare lang/GalCohVan, which divides by N).
    ares, tS, ares_F, add90
  Lean 4 core plus lang/GalCohNorm; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohNorm

namespace GalCohAdd90

open DetChain LibRing GalCohFrob GalCohNorm

section
variable {R : Type} (K : CRing R)

/-- b_N = Σ_(j<N) c_m(j) F^j θ. -/
def ares (F : R → R) (m θ : R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (ares F m θ N) (K.mul (cyc K F m N) (Fpow F N θ))

/-- t_N = Σ_(j<N) F^(j+1) θ. -/
def tS (F : R → R) (θ : R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (tS F θ N) (Fpow F (N + 1) θ)

/-- **F(b_N) = b_N + c_m(N) F^N θ − m t_N.** -/
theorem ares_F (F : R → R) (hFa : ∀ x y, F (K.add x y) = K.add (F x) (F y))
    (hFm : ∀ x y, F (K.mul x y) = K.mul (F x) (F y)) (hF0 : F K.zero = K.zero) (m θ : R) :
    ∀ N, F (ares K F m θ N)
      = K.add (K.add (ares K F m θ N) (K.mul (cyc K F m N) (Fpow F N θ))) (K.neg (K.mul m (tS K F θ N)))
  | 0 => by
    show F K.zero = K.add (K.add K.zero (K.mul K.zero θ)) (K.neg (K.mul m K.zero))
    rw [hF0]
    lib_ring
  | N + 1 => by
    show F (K.add (ares K F m θ N) (K.mul (cyc K F m N) (Fpow F N θ)))
      = K.add (K.add (K.add (ares K F m θ N) (K.mul (cyc K F m N) (Fpow F N θ)))
          (K.mul (K.add (cyc K F m N) (Fpow F N m)) (F (Fpow F N θ))))
          (K.neg (K.mul m (K.add (tS K F θ N) (F (Fpow F N θ)))))
    rw [hFa, hFm, ares_F F hFa hFm hF0 m θ N, cyc_F K F hFa hF0 m N]
    lib_ring

/-- **additive Hilbert 90: Tr m = 0 and Tr θ = 1 give F b = b − m.** -/
theorem add90 (F : R → R) (hFa : ∀ x y, F (K.add x y) = K.add (F x) (F y))
    (hFm : ∀ x y, F (K.mul x y) = K.mul (F x) (F y)) (hF0 : F K.zero = K.zero) (m θ : R) (N : Nat)
    (hm : cyc K F m N = K.zero) (hθ : tS K F θ N = K.one) :
    F (ares K F m θ N) = K.add (ares K F m θ N) (K.neg m) := by
  rw [ares_F K F hFa hFm hF0 m θ N, hm, hθ]
  lib_ring

end

end GalCohAdd90

#print axioms GalCohAdd90.ares
#print axioms GalCohAdd90.tS
#print axioms GalCohAdd90.ares_F
#print axioms GalCohAdd90.add90
