/-
  ym/MomAlpha — T45, G56e-4b5 (a′): the z = −1 moments of the finite Jacobi product as folded weighted sums, and the
  sign of the weighted full sum.  With s_N = (−1)^N, c = prodC (aQ Q) N, ψ₀(j) = (−1)^{N+j}, ψ₂(j) = (−1)^{N+j}(j − N)²:
    m0_sum, m2_sum   s_N M₀(c) = Σ_{j≤2N} c_j ψ₀(j),   s_N M₂(c) = Σ_{j≤2N} c_j ψ₂(j)
    p0_sym, p2_sym   ψ(N − k − 1) = ψ(N + k + 1)
    alpha_fold       s_N M₀(c) = c_N + 2 Σ_{k<N} c_{N+k+1} ψ₀(N+k+1)          (MomFold.fold_gen)
    beta_fold        s_N M₂(c) = 2 Σ_{k<N} c_{N+k+1} ψ₂(N+k+1)
    full_w           M² · s_N M₀(c) − s_N M₂(c) ≥ 0  for every M  (TripleSign.sign_mom, a_n = Q^{2n+1} ≥ 0)
  Lean 4 core only, no axioms.
-/
import ym.MomFold
import ym.TripleSign

namespace MomAlpha

open YMChain LinkIntegral SU2Char HeatPair TripleMom TripleCoef QBinom TripleA

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- ψ₀(j) = (−1)^{N+j} -/
def p0 (N j : Nat) : R := K.mul (pwR K (K.neg K.one) N) (pwR K (K.neg K.one) j)

/-- ψ₂(j) = (−1)^{N+j}(j − N)² -/
def p2 (N j : Nat) : R := K.mul (p0 K N j) (Dq K N j)

theorem m0_sum (Q : R) (N : Nat) :
    K.mul (pwR K (TripleSign.em K) N) (M0 K (TripleSign.em K) (prodC K (aQ K Q) N))
      = sumN K (fun j => K.mul (co K (prodC K (aQ K Q) N) j) (p0 K N j)) (2 * N + 1) := by
  unfold M0 TripleSign.em
  rw [dot_sumN, len_prodC, ← sumN_mul]
  apply sumN_ext
  intro j
  unfold p0
  rw [Nat.zero_add]
  lib_ring

theorem m2_sum (Q : R) (N : Nat) :
    K.mul (pwR K (TripleSign.em K) N) (M2 K (TripleSign.em K) N (prodC K (aQ K Q) N))
      = sumN K (fun j => K.mul (co K (prodC K (aQ K Q) N) j) (p2 K N j)) (2 * N + 1) := by
  unfold M2 TripleSign.em
  rw [dot_sumN, len_prodC, ← sumN_mul]
  apply sumN_ext
  intro j
  unfold p2 p0 Dq
  rw [Nat.zero_add]
  lib_ring

theorem p0_sym (k u N : Nat) (h : k + u + 1 = N) : p0 K N u = p0 K N (N + k + 1) := by
  unfold p0
  subst h
  rw [show k + u + 1 + k + 1 = u + ((k + 1) + (k + 1)) by lib_nat, GKS.pwR_add K (K.neg K.one) u, pwm_even]
  lib_ring

theorem p2_sym (k u N : Nat) (h : k + u + 1 = N) : p2 K N u = p2 K N (N + k + 1) := by
  unfold p2
  rw [p0_sym K k u N h]
  congr 1
  subst h
  unfold Dq
  repeat rw [cN_add]
  lib_ring

theorem alpha_fold (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one) (N : Nat) :
    K.mul (pwR K (TripleSign.em K) N) (M0 K (TripleSign.em K) (prodC K (aQ K Q) N))
      = K.add (K.mul (co K (prodC K (aQ K Q) N) N) (p0 K N N))
          (K.add (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (p0 K N (N + k + 1))) N)
            (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (p0 K N (N + k + 1))) N)) := by
  rw [m0_sum]
  exact MomFold.fold_gen K O F h1 h10 Q hQ hq0 hq1 hqne N (p0 K N) (fun k u h => p0_sym K k u N h)

theorem beta_fold (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one) (N : Nat) :
    K.mul (pwR K (TripleSign.em K) N) (M2 K (TripleSign.em K) N (prodC K (aQ K Q) N))
      = K.add (K.mul (co K (prodC K (aQ K Q) N) N) (p2 K N N))
          (K.add (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (p2 K N (N + k + 1))) N)
            (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (p2 K N (N + k + 1))) N)) := by
  rw [m2_sum]
  exact MomFold.fold_gen K O F h1 h10 Q hQ hq0 hq1 hqne N (p2 K N) (fun k u h => p2_sym K k u N h)

theorem full_w (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (N : Nat) (m : R) :
    O.le K.zero (K.add (K.mul (K.mul m m) (K.mul (pwR K (TripleSign.em K) N) (M0 K (TripleSign.em K) (prodC K (aQ K Q) N))))
      (K.neg (K.mul (pwR K (TripleSign.em K) N) (M2 K (TripleSign.em K) N (prodC K (aQ K Q) N))))) := by
  have hs := TripleSign.sign_mom K O h1 (aQ K Q) (fun n => BDom.pwN K O h1 Q hQ0 (2 * n + 1)) N
  have a := O.mul_nonneg _ _ (QuatUnit.sq_nn K O m) hs.1
  have b := BTail3.negLe K O _ _ hs.2
  have c := O.add_le_add _ _ _ _ a b
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) c
  lib_ring

end MomAlpha

#print axioms MomAlpha.m0_sum
#print axioms MomAlpha.m2_sum
#print axioms MomAlpha.p0_sym
#print axioms MomAlpha.p2_sym
#print axioms MomAlpha.alpha_fold
#print axioms MomAlpha.beta_fold
#print axioms MomAlpha.full_w
