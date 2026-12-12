/-
  ns/QReturn.lean — T37 (goal G859c2-s6g, cover (5)): if Q returns below λ at least once in every m steps, then
  Q_t ≤ 2λ for every t (QDouble from the last return), so νZ_t ≤ 2λ and the budget of BudgetQ holds — the open
  budget_l4h1 reduces to a return-time statement, uniformly in the cutoff.
    q_return    (∀ t, ∃ s, s ≤ t ∧ t ≤ s + m ∧ Q_s ≤ λ), m·c(2λ)² ≤ ν³λ  ⇒  ∀ t, Q_t ≤ 2λ
    budget_ret  the same hypotheses ⇒ ν·Σ_{t<T} b_t ≤ 2C(2λ)·Σ_{t<T} hZ_t
  Lean 4 core plus ns/QWindow.
-/
import ns.QWindow
import ns.CondGlobalP

namespace QReturn
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP

theorem cancel_left : ∀ s d m : Nat, s + d ≤ s + m → d ≤ m
  | 0, d, m, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | s + 1, d, m, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact cancel_left s d m (Nat.le_of_succ_le_succ h)

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem q_return (ν h c lam : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (EnstGlobal.Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (m : Nat) (hm : Le K O.toCone (K.mul (castN K m) (K.mul c (K.mul (K.add lam lam) (K.add lam lam)))) (K.mul (K.mul ν (K.mul ν ν)) lam))
    (ret : ∀ t, ∃ s, s ≤ t ∧ t ≤ s + m ∧ Le K O.toCone (EnstGlobal.Q K ν h Z A s) lam) (t : Nat) :
    Le K O.toCone (EnstGlobal.Q K ν h Z A t) (K.add lam lam) := by
  obtain ⟨s, hs, hts, hQs⟩ := ret t
  obtain ⟨d, hd⟩ := CondGlobalP.le_ex hs
  have hdm : d ≤ m := by
    rw [hd] at hts
    exact cancel_left s d m hts
  have q := QDouble.q_double K O ν h c lam (fun u => Z (s + u)) (fun u => A (s + u)) hν hν0 hh hc
    (fun u => hZ (s + u)) (fun u => hA (s + u)) (fun u => step (s + u)) m hQs hm d hdm
  rw [hd]
  exact q

theorem budget_ret (ν h c C lam : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hC : O.nn C) (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (EnstGlobal.Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (m : Nat) (hm : Le K O.toCone (K.mul (castN K m) (K.mul c (K.mul (K.add lam lam) (K.add lam lam)))) (K.mul (K.mul ν (K.mul ν ν)) lam))
    (ret : ∀ t, ∃ s, s ≤ t ∧ t ≤ s + m ∧ Le K O.toCone (EnstGlobal.Q K ν h Z A s) lam) (T : Nat) :
    Le K O.toCone (K.mul ν (sumN K (bE K h C Z) T))
      (K.mul (K.mul (K.add C C) (K.add lam lam)) (sumN K (fun t => K.mul h (Z t)) T)) :=
  QWindow.budget_upto K O ν h C (K.add lam lam) Z hh hC hZ T (fun t _ =>
    le_trans' K O.toCone _ _ _
      ⟨K.mul (K.mul h (K.mul ν ν)) (A t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t), rfl⟩
      (q_return K O ν h c lam Z A hν hν0 hh hc hZ hA step m hm ret t))

end Gen
end QReturn

#print axioms QReturn.cancel_left
#print axioms QReturn.q_return
#print axioms QReturn.budget_ret
