/-
  ym/MomFold — T45, G56e-4b5 (a′): folding a symmetric weighted coefficient sum of the finite Jacobi product.
  For c = prodC (aQ Q) N (coefficients c_{N±k} = [2N, N±k]_{Q²} Q^{k²}, TripleA.cext/clow, symmetric by G_sym) and any
  weight ψ with ψ(N − k − 1) = ψ(N + k + 1):
      fold_gen   Σ_{j ≤ 2N} c_j ψ_j = c_N ψ_N + 2 Σ_{k<N} c_{N+k+1} ψ_{N+k+1}
  (the generic form of TripleA.twoT_fold). Used with ψ_j = (−1)^{N+j} and ψ_j = (−1)^{N+j}(j − N)² for the
  weighted full sums α^w, β^w of TripleSign.
  Lean 4 core only, no axioms.
-/
import ym.TripleA

namespace MomFold

open YMChain LinkIntegral SU2Char HeatPair TripleMom TripleCoef QBinom TripleA

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem fold_gen (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one) (N : Nat)
    (ψ : Nat → R) (hψ : ∀ k u, k + u + 1 = N → ψ u = ψ (N + k + 1)) :
    sumN K (fun j => K.mul (co K (prodC K (aQ K Q) N) j) (ψ j)) (2 * N + 1)
      = K.add (K.mul (co K (prodC K (aQ K Q) N) N) (ψ N))
          (K.add (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (ψ (N + k + 1))) N)
            (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (ψ (N + k + 1))) N)) := by
  rw [show 2 * N + 1 = N + (N + 1) by lib_nat, TripleA.sumN_split, sumN_shift]
  have rev := TripleA.sumN_rev K N (fun u => K.mul (co K (prodC K (aQ K Q) N) u) (ψ u))
    (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (ψ (N + k + 1))) (by
      intro k u hk
      have hp := hψ k u hk
      subst hk
      show K.mul (co K (prodC K (aQ K Q) (k + u + 1)) u) (ψ u)
        = K.mul (co K (prodC K (aQ K Q) (k + u + 1)) (k + u + 1 + k + 1)) (ψ (k + u + 1 + k + 1))
      rw [hp]
      congr 1
      have e1 : k + u + 1 = (k + 1) + u := by lib_nat
      have cl := clow K O F h10 Q hQ (k + 1) u
      have ce := cext K O F h10 Q hQ ((k + 1) + u) (k + 1)
      have gs := G_sym K O F h1 h10 (K.mul Q Q) hq0 hq1 hqne (k + 1) u
      rw [e1, show k + 1 + u + k + 1 = (k + 1) + u + (k + 1) by lib_nat, cl, ce, gs])
  rw [show N + 0 = N from rfl]
  rw [rev]
  show K.add (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (ψ (N + k + 1))) N)
      (K.add (K.mul (co K (prodC K (aQ K Q) N) N) (ψ N))
        (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + (k + 1))) (ψ (N + (k + 1)))) N)) = _
  rw [sumN_ext K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + (k + 1))) (ψ (N + (k + 1))))
    (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (ψ (N + k + 1))) (fun k => rfl) N]
  lib_ring

end MomFold

#print axioms MomFold.fold_gen
