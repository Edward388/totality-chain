/-
  ym/VPairTail — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e1): regrouping the tail part of a pair.
  For tails T₀(m) = τ_{L+1}(f_m), T₁(m) = τ_{L+2}(f_m) (VTauPair.tau, f_m(d) = (m² − d²) Z^{d²}):
      regroup   T₀(M) − U·T₀(M+1) + U·T₁(M+1) − U·U₂·T₁(M+2)
                  = [T₀(M) − 2U·T₀(M+1) + U·U₂·T₀(M+2)] + U·(T₀ + T₁)(M+1) − U·U₂·(T₀ + T₁)(M+2)
      tail_eq   with VTauPair.tau_pair the sums (T₀ + T₁)(m) become f_m(L+1) − f_m(L+2) + 2(−1)^N f_m(L+N+2).
  Lean 4 core only, no axioms.
-/
import ym.VTauPair

namespace VPairTail

open YMChain LinkIntegral QBinom

variable {R : Type} (K : DetChain.CRing R)

theorem regroup (T0 T1 : Nat → R) (U U2 : R) (M : Nat) :
    K.add (K.add (K.add (T0 M) (K.neg (K.mul U (T0 (M + 1))))) (K.mul U (T1 (M + 1)))) (K.neg (K.mul (K.mul U U2) (T1 (M + 2))))
      = K.add (K.add (K.add (K.add (T0 M) (K.neg (K.mul (K.add U U) (T0 (M + 1))))) (K.mul (K.mul U U2) (T0 (M + 2))))
          (K.mul U (K.add (T0 (M + 1)) (T1 (M + 1)))))
          (K.neg (K.mul (K.mul U U2) (K.add (T0 (M + 2)) (T1 (M + 2))))) := by
  generalize T0 M = a; generalize T0 (M + 1) = b; generalize T0 (M + 2) = c
  generalize T1 (M + 1) = d; generalize T1 (M + 2) = e
  lib_ring

/-- the tail part of a pair, with T₀ = τ_{L+1}, T₁ = τ_{L+2} of the family F m -/
theorem tail_eq (F : Nat → Nat → R) (L N : Nat) (U U2 : R) (M : Nat) :
    K.add (K.add (K.add (VTauPair.tau K (F M) (L + 1) N) (K.neg (K.mul U (VTauPair.tau K (F (M + 1)) (L + 1) N))))
        (K.mul U (VTauPair.tau K (F (M + 1)) (L + 1 + 1) N)))
        (K.neg (K.mul (K.mul U U2) (VTauPair.tau K (F (M + 2)) (L + 1 + 1) N)))
      = K.add (K.add (K.add (K.add (VTauPair.tau K (F M) (L + 1) N)
            (K.neg (K.mul (K.add U U) (VTauPair.tau K (F (M + 1)) (L + 1) N))))
            (K.mul (K.mul U U2) (VTauPair.tau K (F (M + 2)) (L + 1) N)))
          (K.mul U (K.add (K.add (F (M + 1) (L + 1)) (K.neg (F (M + 1) (L + 1 + 1))))
            (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K N) (F (M + 1) (L + 1 + (N + 1))))))))
          (K.neg (K.mul (K.mul U U2) (K.add (K.add (F (M + 2) (L + 1)) (K.neg (F (M + 2) (L + 1 + 1))))
            (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K N) (F (M + 2) (L + 1 + (N + 1)))))))) := by
  rw [regroup K (fun m => VTauPair.tau K (F m) (L + 1) N) (fun m => VTauPair.tau K (F m) (L + 1 + 1) N) U U2 M]
  rw [VTauPair.tau_pair K (F (M + 1)) (L + 1) N, VTauPair.tau_pair K (F (M + 2)) (L + 1) N]

end VPairTail

#print axioms VPairTail.regroup
#print axioms VPairTail.tail_eq
