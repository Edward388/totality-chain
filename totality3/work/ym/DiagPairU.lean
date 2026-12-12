/-
  ym/DiagPairU — T45, G56e-4b5a (first piece): the log-concavity gap of step-2 window sums as a double sum.
    sum_mulR    Σ_{i<n} f i · c = (Σ_{i<n} f i) · c
    prod_sum    (Σ_{i<n} f i)(Σ_{k<m} g k) = Σ_{i<n} Σ_{k<m} f i · g k
    gap_double  (Σ_{e<n} a(2e+1))² − (Σ_{e<n} a(2e))(Σ_{e<n} a(2e+2))
                  = Σ_{e<n} Σ_{f<n} (a(2e+1)·a(2f+1) − a(2e)·a(2f+2))
  With a k = g(j+k) this is W(j+1)² − W(j)W(j+2) for the window sums of UMid; the pairs (2e+1, 2f+1) and
  (2e, 2f+2) lie on the same antidiagonal, which is the starting point of the diagonal pairing of G56e-4b5.
  Lean 4 core only, no axioms.
-/
import ym.SumComm
import ym.HeatFac

namespace DiagPairU

open YMChain

variable {R : Type} (K : DetChain.CRing R)

theorem sum_mulR (c : R) (f : Nat → R) (n : Nat) :
    QBinom.sumN K (fun i => K.mul (f i) c) n = K.mul (QBinom.sumN K f n) c := by
  rw [K.mul_comm (QBinom.sumN K f n) c, ← QBinom.sumN_mul K c f n]
  exact QBinom.sumN_ext K _ _ (fun i => K.mul_comm (f i) c) n

theorem prod_sum (f g : Nat → R) (n m : Nat) :
    K.mul (QBinom.sumN K f n) (QBinom.sumN K g m)
      = QBinom.sumN K (fun i => QBinom.sumN K (fun k => K.mul (f i) (g k)) m) n := by
  rw [← sum_mulR K (QBinom.sumN K g m) f n]
  exact QBinom.sumN_ext K _ _ (fun i => (QBinom.sumN_mul K (f i) g m).symm) n

theorem gap_double (a : Nat → R) (n : Nat) :
    K.add (K.mul (QBinom.sumN K (fun e => a (2 * e + 1)) n) (QBinom.sumN K (fun e => a (2 * e + 1)) n))
      (K.neg (K.mul (QBinom.sumN K (fun e => a (2 * e)) n) (QBinom.sumN K (fun e => a (2 * e + 2)) n)))
    = QBinom.sumN K (fun e => QBinom.sumN K (fun f =>
        K.add (K.mul (a (2 * e + 1)) (a (2 * f + 1))) (K.neg (K.mul (a (2 * e)) (a (2 * f + 2))))) n) n := by
  rw [prod_sum K (fun e => a (2 * e + 1)) (fun e => a (2 * e + 1)) n n,
    prod_sum K (fun e => a (2 * e)) (fun e => a (2 * e + 2)) n n,
    ← HeatFac.sumN_neg K, ← QBinom.sumN_add K]
  apply QBinom.sumN_ext K
  intro e
  rw [← HeatFac.sumN_neg K, ← QBinom.sumN_add K]

end DiagPairU

#print axioms DiagPairU.sum_mulR
#print axioms DiagPairU.prod_sum
#print axioms DiagPairU.gap_double
