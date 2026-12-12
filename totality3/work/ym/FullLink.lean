/-
  ym/FullLink — T45, G56e-4b5 ②: the weighted window sum S_N of f_M(d) = c_{N+d}·(M² − d²) (c = prodC (aQ Q) N,
  c_{N+d} = [2N, N+d]_{Q²}Q^{d²}) is the moment combination of TripleSign:
      SN_full   S_N(f_M) = M² · s_N M₀(c) − s_N M₂(c)          (so S_N(f_M) ≥ 0 by MomAlpha.full_w)
  where S_σ is AltSplit.Sm (f 0 + 2 Σ_{d<σ} (−1)^{d+1} f(d+1)).
  Lean 4 core only, no axioms.
-/
import ym.MomAlpha
import ym.AltSplit

namespace FullLink

open YMChain LinkIntegral SU2Char HeatPair TripleMom TripleCoef QBinom TripleA

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- f_M(d) = c_{N+d}·(m² − d²) -/
def fM (c : List R) (N : Nat) (m : R) (d : Nat) : R :=
  K.mul (co K c (N + d)) (K.add (K.mul m m) (K.neg (K.mul (cN K d) (cN K d))))

theorem p0_mid (N : Nat) : MomAlpha.p0 K N N = K.one := by
  unfold MomAlpha.p0
  rw [← GKS.pwR_add]
  exact pwm_even K N

theorem p0_off (N k : Nat) : MomAlpha.p0 K N (N + k + 1) = AltSplit.sgn K (k + 1) := by
  unfold MomAlpha.p0 AltSplit.sgn
  rw [show N + k + 1 = N + (k + 1) from rfl, GKS.pwR_add K _ N (k + 1),
    show K.mul (pwR K (K.neg K.one) N) (K.mul (pwR K (K.neg K.one) N) (pwR K (K.neg K.one) (k + 1)))
      = K.mul (K.mul (pwR K (K.neg K.one) N) (pwR K (K.neg K.one) N)) (pwR K (K.neg K.one) (k + 1)) by lib_ring,
    ← GKS.pwR_add, pwm_even, K.one_mul]

theorem dq_mid (N : Nat) : Dq K N N = K.zero := by
  unfold Dq
  rw [K.add_neg]
  lib_ring

theorem dq_off (N k : Nat) : Dq K N (N + k + 1) = K.mul (cN K (k + 1)) (cN K (k + 1)) := by
  unfold Dq
  rw [show N + k + 1 = N + (k + 1) from rfl, cN_add K N (k + 1)]
  lib_ring

theorem SN_full (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one) (N : Nat) (m : R) :
    AltSplit.Sm K (fM K (prodC K (aQ K Q) N) N m) N
      = K.add (K.mul (K.mul m m) (K.mul (pwR K (TripleSign.em K) N) (M0 K (TripleSign.em K) (prodC K (aQ K Q) N))))
          (K.neg (K.mul (pwR K (TripleSign.em K) N) (M2 K (TripleSign.em K) N (prodC K (aQ K Q) N)))) := by
  rw [MomAlpha.alpha_fold K O F h1 h10 Q hQ hq0 hq1 hqne N, MomAlpha.beta_fold K O F h1 h10 Q hQ hq0 hq1 hqne N]
  generalize prodC K (aQ K Q) N = c
  have hα : sumN K (fun k => K.mul (co K c (N + k + 1)) (MomAlpha.p0 K N (N + k + 1))) N
      = sumN K (fun k => K.mul (AltSplit.sgn K (k + 1)) (co K c (N + k + 1))) N :=
    sumN_ext K _ _ (fun k => by rw [p0_off]; lib_ring) N
  have hβ : sumN K (fun k => K.mul (co K c (N + k + 1)) (MomAlpha.p2 K N (N + k + 1))) N
      = sumN K (fun k => K.mul (AltSplit.sgn K (k + 1))
          (K.mul (co K c (N + k + 1)) (K.mul (cN K (k + 1)) (cN K (k + 1))))) N :=
    sumN_ext K _ _ (fun k => by unfold MomAlpha.p2; rw [p0_off, dq_off]; lib_ring) N
  have hL : sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (fM K c N m (d + 1))) N
      = K.add (K.mul (K.mul m m) (sumN K (fun k => K.mul (AltSplit.sgn K (k + 1)) (co K c (N + k + 1))) N))
          (K.neg (sumN K (fun k => K.mul (AltSplit.sgn K (k + 1))
            (K.mul (co K c (N + k + 1)) (K.mul (cN K (k + 1)) (cN K (k + 1))))) N)) := by
    rw [← sumN_mul, TripleA.neg_sumN, ← sumN_add]
    apply sumN_ext
    intro k
    show K.mul (AltSplit.sgn K (k + 1)) (K.mul (co K c (N + k + 1))
      (K.add (K.mul m m) (K.neg (K.mul (cN K (k + 1)) (cN K (k + 1)))))) = _
    lib_ring
  unfold AltSplit.Sm
  rw [hα, hβ, hL]
  unfold MomAlpha.p2
  rw [p0_mid, dq_mid]
  have h0 : fM K c N m 0 = K.mul (co K c N) (K.add (K.mul m m) (K.neg (K.mul K.zero K.zero))) := rfl
  rw [h0]
  generalize sumN K (fun k => K.mul (AltSplit.sgn K (k + 1)) (co K c (N + k + 1))) N = A
  generalize sumN K (fun k => K.mul (AltSplit.sgn K (k + 1))
    (K.mul (co K c (N + k + 1)) (K.mul (cN K (k + 1)) (cN K (k + 1))))) N = B
  generalize co K c N = c0
  lib_ring

end FullLink

#print axioms FullLink.p0_mid
#print axioms FullLink.p0_off
#print axioms FullLink.dq_mid
#print axioms FullLink.dq_off
#print axioms FullLink.SN_full
