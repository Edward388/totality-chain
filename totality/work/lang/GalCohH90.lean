/-
  lang/GalCohH90 — LGL Shimura step, piece E4 (Hilbert's theorem 90 for the cyclic Frobenius group, through the
  Lagrange resolvent). Let F be a ring endomorphism of a commutative ring (additive, multiplicative, F 1 = 1, F 0 = 0)
  and m an element. The multiplicative cocycle P_j = m F(m) ⋯ F^(j−1)(m) (mcyc) satisfies m F(P_j) = P_(j+1)
  (mcyc_F). For θ the resolvent b_N = Σ_(j<N) P_j F^j(θ) (res) satisfies
      m F(b_N) = b_N + P_N F^N(θ) − θ                                  (res_F)
  so if the norm P_N = m F(m) ⋯ F^(N−1)(m) is 1 and F^N θ = θ, then m F(b) = b (hilbert90): m = b / F(b) whenever
  b is a unit, i.e. every 1-cocycle of norm one is a coboundary (H^1(Z/N, L^×) = 1 once a resolvent is invertible).
    mcyc, mcyc_F, res, res_F, hilbert90
  Lean 4 core plus lang/GalCohFrob; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohFrob

namespace GalCohH90

open DetChain LibRing GalCohFrob

section
variable {R : Type} (K : CRing R)

/-- P_0 = 1, P_(j+1) = P_j F^j(m). -/
def mcyc (F : R → R) (m : R) : Nat → R
  | 0 => K.one
  | j + 1 => K.mul (mcyc F m j) (Fpow F j m)

/-- **m F(P_j) = P_(j+1).** -/
theorem mcyc_F (F : R → R) (hFm : ∀ x y, F (K.mul x y) = K.mul (F x) (F y)) (hF1 : F K.one = K.one) (m : R) :
    ∀ j, K.mul m (F (mcyc K F m j)) = mcyc K F m (j + 1)
  | 0 => by
    show K.mul m (F K.one) = K.mul K.one m
    rw [hF1]
    lib_ring
  | j + 1 => by
    show K.mul m (F (K.mul (mcyc K F m j) (Fpow F j m))) = K.mul (mcyc K F m (j + 1)) (F (Fpow F j m))
    rw [hFm, ← mcyc_F F hFm hF1 m j]
    lib_ring

/-- the resolvent b_N = Σ_(j<N) P_j F^j(θ). -/
def res (F : R → R) (m θ : R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (res F m θ N) (K.mul (mcyc K F m N) (Fpow F N θ))

/-- **m F(b_N) = b_N + P_N F^N(θ) − θ.** -/
theorem res_F (F : R → R) (hFa : ∀ x y, F (K.add x y) = K.add (F x) (F y))
    (hFm : ∀ x y, F (K.mul x y) = K.mul (F x) (F y)) (hF1 : F K.one = K.one) (hF0 : F K.zero = K.zero) (m θ : R) :
    ∀ N, K.mul m (F (res K F m θ N)) = K.add (K.add (res K F m θ N) (K.mul (mcyc K F m N) (Fpow F N θ))) (K.neg θ)
  | 0 => by
    show K.mul m (F K.zero) = K.add (K.add K.zero (K.mul K.one θ)) (K.neg θ)
    rw [hF0]
    lib_ring
  | N + 1 => by
    show K.mul m (F (K.add (res K F m θ N) (K.mul (mcyc K F m N) (Fpow F N θ))))
      = K.add (K.add (K.add (res K F m θ N) (K.mul (mcyc K F m N) (Fpow F N θ)))
          (K.mul (mcyc K F m (N + 1)) (F (Fpow F N θ)))) (K.neg θ)
    rw [hFa, hFm, ← mcyc_F K F hFm hF1 m N]
    have e : K.mul m (K.add (F (res K F m θ N)) (K.mul (F (mcyc K F m N)) (F (Fpow F N θ))))
        = K.add (K.mul m (F (res K F m θ N))) (K.mul (K.mul m (F (mcyc K F m N))) (F (Fpow F N θ))) := by lib_ring
    rw [e, res_F F hFa hFm hF1 hF0 m θ N]
    lib_ring

/-- **Hilbert 90: if P_N = 1 and F^N θ = θ then m F(b_N) = b_N.** -/
theorem hilbert90 (F : R → R) (hFa : ∀ x y, F (K.add x y) = K.add (F x) (F y))
    (hFm : ∀ x y, F (K.mul x y) = K.mul (F x) (F y)) (hF1 : F K.one = K.one) (hF0 : F K.zero = K.zero) (m θ : R)
    (N : Nat) (hN : mcyc K F m N = K.one) (hθ : Fpow F N θ = θ) :
    K.mul m (F (res K F m θ N)) = res K F m θ N := by
  rw [res_F K F hFa hFm hF1 hF0 m θ N, hN, hθ]
  lib_ring

end

end GalCohH90

#print axioms GalCohH90.mcyc
#print axioms GalCohH90.mcyc_F
#print axioms GalCohH90.res
#print axioms GalCohH90.res_F
#print axioms GalCohH90.hilbert90
