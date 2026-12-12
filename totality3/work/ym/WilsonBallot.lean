/-
  ym/WilsonBallot — T45, G51 step: the ballot form of the SU(2) Wilson coefficients.
    P(n+2k, 0, n) · k! · (n+k+1)! = (n+1) · (n+2k)!
  (reflection GaussCatalan.refl + SU2CharExp.ch_fact), so the k-th term of c_n = Σ_k t^{n+2k}/(n+2k)! · P(n+2k,0,n)
  is (n+1) t^{n+2k}/(k!(n+k+1)!), i.e. a_n = c_n/(n+1) = Σ_k t^{n+2k}/(k!(n+k+1)!) = I_{n+1}(2t)/t.
  Lean 4 core only, no axioms.
-/
import ym.GaussCatalan
import ym.TuranCoef

namespace WilsonBallot

open SU2Haar SU2CharExp GaussCatalan

theorem ballot (n k : Nat) : P (n + 2 * k) 0 n * (fact k * fact (n + k + 1)) = (n + 1) * fact (n + 2 * k) := by
  have hr := refl (n + 2 * k) k n rfl
  have h1 := ch_fact (n + 2 * k) (n + k) k (by lib_nat)
  rw [show n + k + k = n + 2 * k by lib_nat] at h1
  cases k with
  | zero =>
    have hcp : cp (n + 2 * 0) 0 = 0 := rfl
    rw [hcp, Nat.add_zero, ch_zero_r] at hr
    rw [hr]
    show 1 * (1 * (fact (n + 0 + 1))) = (n + 1) * fact (n + 2 * 0)
    rw [show n + 0 + 1 = n + 1 from rfl, show n + 2 * 0 = n by lib_nat]
    show 1 * (1 * (fact n * (n + 1))) = (n + 1) * fact n
    lib_nat
  | succ k =>
    have h2 := ch_fact (n + 2 * (k + 1)) (n + k + 2) k (by lib_nat)
    rw [show n + k + 2 + k = n + 2 * (k + 1) by lib_nat] at h2
    have hcp : cp (n + 2 * (k + 1)) (k + 1) = ch (n + 2 * (k + 1)) k := rfl
    rw [hcp] at hr
    -- (P + ch(m,k)) X = ch(m,k+1) X, with X = (k+1)! (n+k+2)!
    have eA : ch (n + 2 * (k + 1)) (k + 1) * (fact (k + 1) * fact (n + (k + 1) + 1))
        = fact (n + 2 * (k + 1)) * (n + k + 2) := by
      rw [show fact (n + (k + 1) + 1) = fact (n + k + 1) * (n + k + 2) from rfl, ← h1]
      show _ = ch (n + 2 * (k + 1)) (k + 1) * fact (n + k + 1) * fact (k + 1) * (n + k + 2)
      lib_nat
    have eB : ch (n + 2 * (k + 1)) k * (fact (k + 1) * fact (n + (k + 1) + 1))
        = fact (n + 2 * (k + 1)) * (k + 1) := by
      rw [show fact (k + 1) = fact k * (k + 1) from rfl, show n + (k + 1) + 1 = n + k + 2 by lib_nat, ← h2]
      lib_nat
    apply TuranCoef.add_cancel _ _ (fact (n + 2 * (k + 1)) * (k + 1))
    rw [← eB, show P (n + 2 * (k + 1)) 0 n * (fact (k + 1) * fact (n + (k + 1) + 1))
        + ch (n + 2 * (k + 1)) k * (fact (k + 1) * fact (n + (k + 1) + 1))
        = (P (n + 2 * (k + 1)) 0 n + ch (n + 2 * (k + 1)) k) * (fact (k + 1) * fact (n + (k + 1) + 1)) by lib_nat, hr, eA, eB]
    lib_nat

end WilsonBallot

#print axioms WilsonBallot.ballot
