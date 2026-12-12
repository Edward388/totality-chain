/-
  ns/HighFix.lean — T37 G795-P, lemma P5c-i: absorbing the high-shell term on the right-hand side, over an ordered
  field. When the bad-step bracket contains the high shells themselves (A/(K+2)² ≤ λ' + X/(K+2)² on damped modes),
  RunBudget gives X ≤ 2(X_0 + a + bX); for 4b ≤ 1 and X ≥ 0 this closes:
      absorb      X ≤ c + bX, 2b ≤ 1, X ≥ 0  ⇒  X ≤ 2c
      fix_two     X ≤ 2(X_0 + a + bX), 4b ≤ 1, X ≥ 0  ⇒  X ≤ 4(X_0 + a)
  The smallness 4b ≤ 1 is a condition on h, K and #bad (b = 2·c·E·#bad·h²/(K+2)²), not on the data.

  Lean 4 core plus ns/HighRec. Proofs by hand.
-/
import ns.HighRec

namespace HighFix
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **X ≤ c + bX, 2b ≤ 1, X ≥ 0 ⇒ X ≤ 2c** -/
theorem absorb (X c b : R) (hX : O.nn X) (h : Le K O.toCone X (K.add c (K.mul b X)))
    (hb : Le K O.toCone (K.mul (K.add K.one K.one) b) K.one) :
    Le K O.toCone X (K.mul (K.add K.one K.one) c) := by
  obtain ⟨d, hd, ed⟩ := h
  obtain ⟨e, he, ee⟩ := hb
  refine ⟨K.add (K.add d d) (K.mul e X), O.nn_add _ _ (O.nn_add _ _ hd hd) (O.nn_mul _ _ he hX), ?_⟩
  calc K.add X (K.add (K.add d d) (K.mul e X))
      = K.add (K.add (K.mul (K.add K.one K.one) (K.add X d)) (K.mul X (K.add (K.mul (K.add K.one K.one) b) e)))
          (K.neg (K.add X (K.mul (K.add K.one K.one) (K.mul b X)))) := by lib_ring
    _ = K.add (K.add (K.mul (K.add K.one K.one) (K.add c (K.mul b X))) (K.mul X K.one))
          (K.neg (K.add X (K.mul (K.add K.one K.one) (K.mul b X)))) := by rw [ed, ee]
    _ = K.mul (K.add K.one K.one) c := by lib_ring

/-- **X ≤ 2(X_0 + a + bX), 4b ≤ 1, X ≥ 0 ⇒ X ≤ 4(X_0 + a)** -/
theorem fix_two (X X0 a b : R) (hX : O.nn X)
    (h : Le K O.toCone X (K.mul (K.add K.one K.one) (K.add (K.add X0 a) (K.mul b X))))
    (hb : Le K O.toCone (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) b) K.one) :
    Le K O.toCone X (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add X0 a)) := by
  have h' : Le K O.toCone X (K.add (K.mul (K.add K.one K.one) (K.add X0 a)) (K.mul (K.mul (K.add K.one K.one) b) X)) := by
    obtain ⟨d, hd, ed⟩ := h
    exact ⟨d, hd, by rw [ed]; lib_ring⟩
  have hb' : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) b)) K.one := by
    obtain ⟨e, he, ee⟩ := hb
    refine ⟨e, he, ?_⟩
    calc K.add (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) b)) e
        = K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) b) e := by lib_ring
      _ = K.one := ee
  have r := absorb K O X _ _ hX h' hb'
  obtain ⟨d, hd, ed⟩ := r
  exact ⟨d, hd, by rw [ed]; lib_ring⟩

end HighFix

#print axioms HighFix.absorb
#print axioms HighFix.fix_two
