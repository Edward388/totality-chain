/-
  ym/VPairSplit — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e7): the tail bracket of a pair as h-part + ρ-part.
  For T₀(m) = τ_{L+1}(F_m), T₁(m) = τ_{L+2}(F_m) (VTauPair.tau), H = T₀ + T₁, ρ = T₀ − T₁:
      tail_hr     2·[T₀(M) − U·T₀(M+1) + U·T₁(M+1) − V·T₁(M+2)]
                    = [H(M) − V·H(M+2)] + [ρ(M) − 2U·ρ(M+1) + V·ρ(M+2)]
      tail_split  with VTauPair.tau_pair, H(m) = F_m(L+1) − F_m(L+2) + 2·s_N·F_m(L+N+2), so
                  2·bracket = [D_M − V·D_{M+2}] + 2·s_N·[F_M(L+N+2) − V·F_{M+2}(L+N+2)] + [ρ-bracket]
                  (D_m = F_m(L+1) − F_m(L+2); D_M − Z^{4M+4}·D_{M+2} ≥ 0 is VHPart.hpart_nonneg).
  Lean 4 core only, no axioms.
-/
import ym.VPairTail

namespace VPairSplit

open YMChain LinkIntegral

variable {R : Type} (K : DetChain.CRing R)

theorem tail_hr (T0 T1 : Nat → R) (U V : R) (M : Nat) :
    K.mul (K.add K.one K.one)
        (K.add (K.add (K.add (T0 M) (K.neg (K.mul U (T0 (M + 1))))) (K.mul U (T1 (M + 1)))) (K.neg (K.mul V (T1 (M + 2)))))
      = K.add (K.add (K.add (T0 M) (T1 M)) (K.neg (K.mul V (K.add (T0 (M + 2)) (T1 (M + 2))))))
          (K.add (K.add (K.add (T0 M) (K.neg (T1 M))) (K.neg (K.mul (K.add U U) (K.add (T0 (M + 1)) (K.neg (T1 (M + 1)))))))
            (K.mul V (K.add (T0 (M + 2)) (K.neg (T1 (M + 2)))))) := by
  generalize T0 M = a; generalize T0 (M + 1) = b; generalize T0 (M + 2) = c
  generalize T1 M = d; generalize T1 (M + 1) = e; generalize T1 (M + 2) = g
  lib_ring

/-- the tail bracket = h-part + end term + ρ-part -/
theorem tail_split (F : Nat → Nat → R) (L N : Nat) (U V : R) (M : Nat) :
    K.mul (K.add K.one K.one)
        (K.add (K.add (K.add (VTauPair.tau K (F M) (L + 1) N) (K.neg (K.mul U (VTauPair.tau K (F (M + 1)) (L + 1) N))))
          (K.mul U (VTauPair.tau K (F (M + 1)) (L + 1 + 1) N)))
          (K.neg (K.mul V (VTauPair.tau K (F (M + 2)) (L + 1 + 1) N))))
      = K.add (K.add
          (K.add (K.add (F M (L + 1)) (K.neg (F M (L + 1 + 1))))
            (K.neg (K.mul V (K.add (F (M + 2) (L + 1)) (K.neg (F (M + 2) (L + 1 + 1)))))))
          (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K N)
            (K.add (F M (L + 1 + (N + 1))) (K.neg (K.mul V (F (M + 2) (L + 1 + (N + 1)))))))))
          (K.add (K.add (K.add (VTauPair.tau K (F M) (L + 1) N) (K.neg (VTauPair.tau K (F M) (L + 1 + 1) N)))
              (K.neg (K.mul (K.add U U) (K.add (VTauPair.tau K (F (M + 1)) (L + 1) N)
                (K.neg (VTauPair.tau K (F (M + 1)) (L + 1 + 1) N))))))
            (K.mul V (K.add (VTauPair.tau K (F (M + 2)) (L + 1) N) (K.neg (VTauPair.tau K (F (M + 2)) (L + 1 + 1) N))))) := by
  rw [tail_hr K (fun m => VTauPair.tau K (F m) (L + 1) N) (fun m => VTauPair.tau K (F m) (L + 1 + 1) N) U V M]
  show K.add (K.add (K.add (VTauPair.tau K (F M) (L + 1) N) (VTauPair.tau K (F M) (L + 1 + 1) N))
      (K.neg (K.mul V (K.add (VTauPair.tau K (F (M + 2)) (L + 1) N) (VTauPair.tau K (F (M + 2)) (L + 1 + 1) N))))) _ = _
  rw [VTauPair.tau_pair K (F M) (L + 1) N, VTauPair.tau_pair K (F (M + 2)) (L + 1) N]
  generalize AltSplit.sgn K N = s
  generalize F M (L + 1) = a; generalize F M (L + 1 + 1) = b; generalize F M (L + 1 + (N + 1)) = c
  generalize F (M + 2) (L + 1) = a2; generalize F (M + 2) (L + 1 + 1) = b2; generalize F (M + 2) (L + 1 + (N + 1)) = c2
  generalize VTauPair.tau K (F M) (L + 1) N = t0; generalize VTauPair.tau K (F M) (L + 1 + 1) N = t1
  generalize VTauPair.tau K (F (M + 1)) (L + 1) N = u0; generalize VTauPair.tau K (F (M + 1)) (L + 1 + 1) N = u1
  generalize VTauPair.tau K (F (M + 2)) (L + 1) N = w0; generalize VTauPair.tau K (F (M + 2)) (L + 1 + 1) N = w1
  lib_ring

end VPairSplit

#print axioms VPairSplit.tail_hr
#print axioms VPairSplit.tail_split
