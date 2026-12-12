/-
  ns/QWindow.lean — T37 (goal G859c2-s6g): the time budget on one doubling window, over an ordered ring with ν ≠ 0.
  With b_t = 2hC·Z_t² (CondEnstP.bE) and the Q step of EnstGlobal.q_le:
    budget_upto   νZ_t ≤ L for t < T  ⇒  ν·Σ_{t<T} b_t ≤ 2CL·Σ_{t<T} hZ_t
    q_window      Q_0 ≤ λ, m·c(2λ)² ≤ ν³λ  ⇒  ν·Σ_{t<m+1} b_t ≤ 2C(2λ)·Σ_{t<m+1} hZ_t
  — on a window of length ≈ ν³/(4cλ) after a step with Q ≤ λ the budget is controlled by the energy (Σ hZ).
  Lean 4 core plus ns/QDouble, ns/BudgetQ.
-/
import ns.QDouble
import ns.BudgetQ

namespace QWindow
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem budget_upto (ν h C L : R) (Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (hZ : ∀ t, O.nn (Z t)) :
    ∀ T, (∀ t, t < T → Le K O.toCone (K.mul ν (Z t)) L) →
      Le K O.toCone (K.mul ν (sumN K (bE K h C Z) T)) (K.mul (K.mul (K.add C C) L) (sumN K (fun t => K.mul h (Z t)) T))
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add (K.mul ν K.zero) K.zero = K.mul _ K.zero; lib_ring⟩
  | T + 1, hl => by
    have ih := budget_upto ν h C L Z hh hC hZ T (fun t ht => hl t (Nat.lt_succ_of_lt ht))
    have tq : Le K O.toCone (K.mul ν (bE K h C Z T)) (K.mul (K.mul (K.add C C) L) (K.mul h (Z T))) := by
      obtain ⟨e, he, E⟩ := hl T (Nat.lt_succ_self T)
      refine ⟨K.mul (K.mul (K.add h h) C) (K.mul (Z T) e), O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ hh hh) hC)
        (O.nn_mul _ _ (hZ T) he), ?_⟩
      rw [← E]
      show K.add (K.mul ν (K.mul (K.add h h) (K.mul C (K.mul (Z T) (Z T))))) _ = _
      lib_ring
    have s := le_add' K O.toCone _ _ _ _ ih tq
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩)
    · show K.add (K.mul ν (K.add (sumN K (bE K h C Z) T) (bE K h C Z T))) K.zero
        = K.add (K.mul ν (sumN K (bE K h C Z) T)) (K.mul ν (bE K h C Z T))
      generalize sumN K (bE K h C Z) T = S
      generalize bE K h C Z T = b
      lib_ring
    · show _ = K.mul (K.mul (K.add C C) L) (K.add (sumN K (fun t => K.mul h (Z t)) T) (K.mul h (Z T)))
      generalize sumN K (fun t => K.mul h (Z t)) T = S
      lib_ring

/-- **Budget on a doubling window.** -/
theorem q_window (ν h c C lam : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hC : O.nn C) (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (EnstGlobal.Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (m : Nat) (h0 : Le K O.toCone (EnstGlobal.Q K ν h Z A 0) lam)
    (hm : Le K O.toCone (K.mul (castN K m) (K.mul c (K.mul (K.add lam lam) (K.add lam lam)))) (K.mul (K.mul ν (K.mul ν ν)) lam)) :
    Le K O.toCone (K.mul ν (sumN K (bE K h C Z) (m + 1)))
      (K.mul (K.mul (K.add C C) (K.add lam lam)) (sumN K (fun t => K.mul h (Z t)) (m + 1))) :=
  budget_upto K O ν h C (K.add lam lam) Z hh hC hZ (m + 1) (fun t ht =>
    le_trans' K O.toCone _ _ _
      ⟨K.mul (K.mul h (K.mul ν ν)) (A t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t), rfl⟩
      (QDouble.q_double K O ν h c lam Z A hν hν0 hh hc hZ hA step m h0 hm t (Nat.le_of_lt_succ ht)))

end Gen
end QWindow

#print axioms QWindow.budget_upto
#print axioms QWindow.q_window
