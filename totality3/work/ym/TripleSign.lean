/-
  ym/TripleSign — T45, G56e-4b5 (a′): signs of the z = −1 moments of the finite Jacobi product.
  For c = prodC a N (coefficients of ∏_{n<N}(1 + a_n z)(1 + a_n/z), offset N) and e = −1, with s_N = (−1)^N:
      s_N · M₀(c) ≥ 0,        s_N · M₂(c) ≤ 0          (every a_n ≥ 0)
  by TripleMom.M0_mulF / M2_mulF:  s_{N+1}M₀′ = (1 − a)² s_N M₀,  s_{N+1}M₂′ = (1 − a)² s_N M₂ − 2a s_N M₀.
  With a_n = Q^{2n+1} (TripleCoef) these are α^w = Σ_k (−1)^k w_k Q^{k²} ≥ 0 and β^w = −Σ_k (−1)^k w_k k² Q^{k²} ≥ 0
  (weights w_k = [2N, N+k]_{Q²}), the weighted full sums of G56e-4b5: M²α^w + β^w ≥ 0 for every M.
  Lean 4 core only, no axioms.
-/
import ym.TripleMom
import ym.QuatUnit
import ym.BTail3
import ym.HeatGoodL

namespace TripleSign

open YMChain LinkIntegral SU2Char SU2Haar HeatPair TripleMom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- e = −1 -/
def em : R := K.neg K.one

theorem em_sq : K.mul (em K) (em K) = K.one := by unfold em; lib_ring

theorem step0 (a s m : R) :
    K.mul (K.mul s (em K)) (K.mul (K.mul (em K) (K.mul (K.add K.one (K.mul (em K) a)) (K.add K.one (K.mul (em K) a)))) m)
      = K.mul (TripleMom.sq K (K.add K.one (K.mul (em K) a))) (K.mul s m) := by
  unfold em TripleMom.sq; lib_ring

theorem step2 (a s m0 m2 : R) :
    K.mul (K.mul s (em K)) (K.mul (em K) (K.add (K.mul (TripleMom.sq K (K.add K.one (K.mul (em K) a))) m2)
      (K.mul (K.add (K.mul (em K) a) (K.mul (em K) a)) m0)))
      = K.add (K.mul (TripleMom.sq K (K.add K.one (K.mul (em K) a))) (K.mul s m2)) (K.neg (K.mul (K.add a a) (K.mul s m0))) := by
  unfold em TripleMom.sq; lib_ring

theorem sign_mom (h1 : O.le K.zero K.one) (a : Nat → R) (ha : ∀ n, O.le K.zero (a n)) : ∀ N,
    O.le K.zero (K.mul (pwR K (em K) N) (TripleMom.M0 K (em K) (TripleMom.prodC K a N))) ∧
    O.le (K.mul (pwR K (em K) N) (TripleMom.M2 K (em K) N (TripleMom.prodC K a N))) K.zero
  | 0 => by
    refine ⟨O.le_trans _ _ _ h1 (N0Close.le_eq K O _ _ ?_), N0Close.le_eq K O _ _ ?_⟩
    · show K.one = K.mul K.one (K.add (K.mul K.one K.one) K.zero)
      lib_ring
    · show K.mul K.one (K.add (K.mul K.one (K.mul K.one (K.mul (K.add (cN K 0) (K.neg (cN K 0)))
        (K.add (cN K 0) (K.neg (cN K 0)))))) K.zero) = K.zero
      rw [K.add_neg]
      lib_ring
  | N + 1 => by
    obtain ⟨h0, h2⟩ := sign_mom h1 a ha N
    have hs : O.le K.zero (TripleMom.sq K (K.add K.one (K.mul (em K) (a N)))) := QuatUnit.sq_nn K O _
    refine ⟨?_, ?_⟩
    · show O.le K.zero (K.mul (K.mul (pwR K (em K) N) (em K)) (TripleMom.M0 K (em K) (TripleMom.mulF K (a N) (TripleMom.prodC K a N))))
      rw [TripleMom.M0_mulF K (em K) (a N) (em_sq K), step0 K]
      exact O.mul_nonneg _ _ hs h0
    · show O.le (K.mul (K.mul (pwR K (em K) N) (em K)) (TripleMom.M2 K (em K) (N + 1) (TripleMom.mulF K (a N) (TripleMom.prodC K a N)))) K.zero
      rw [TripleMom.M2_mulF K (em K) (a N) (em_sq K), step2 K]
      have p1 := O.mul_le_mul_right _ _ _ h2 hs
      have p2 := O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ (ha N) (ha N)) h0
      have p3 := BTail3.negLe K O _ _ p2
      have p4 := O.add_le_add _ _ _ _ p1 p3
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ p4 (N0Close.le_eq K O _ _ ?_))
      · lib_ring
      · lib_ring

end TripleSign

#print axioms TripleSign.em_sq
#print axioms TripleSign.step0
#print axioms TripleSign.step2
#print axioms TripleSign.sign_mom
