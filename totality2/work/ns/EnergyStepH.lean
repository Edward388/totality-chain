/-
  ns/EnergyStepH.lean — T37 goal G795cnB-E (the energy part, one step in iteration form): over an ordered ring
  without zero divisors, the one-step bound of an approximate Crank-Nicolson step (ns/CNResid3.cn_energy_step with
  Young parameter c = h)
      2h E' <= 2h E + h^2 (2E' + 2E) + Q
  with h > 0, h ih = 1, 2h <= 1, E, Q >= 0 gives the iteration form of ns/EnergyIter:
      E' <= (1 + 4h) E + Q ih.
  Multiply the target by M = 2h(1 - h) > 0; M (RHS - E') = 4h^2 (1 - 2h) E + (1 - 2h) h b + d + (the step equation),
  with b = Q ih, Q = h b; cancel M (ns/YoungM.pos_cancel).
    nn_eq'        rewriting a nonnegative
    one_ne_of     h nonzero, h ih = 1 gives 1 nonzero
    m_ne          2h(1 - h) is nonzero
    step_h        the statement
  Lean 4 core plus ns/YoungM, ns/EnergyIter. Proofs by hand.
-/
import ns.YoungM
import ns.EnergyIter

namespace EnergyStepH
open DetChain NSChain DyadicSmallGlobal LibRing

section
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem nn_eq' {a b : R} (e : a = b) (h : O.nn b) : O.nn a := by
  rw [e]
  exact h

theorem one_ne_of (c ih : R) (hc0 : c ≠ K.zero) (_h1 : K.mul c ih = K.one) : K.one ≠ K.zero := fun e =>
  hc0 (calc c = K.mul c K.one := by lib_ring
    _ = K.mul c K.zero := by rw [e]
    _ = K.zero := by lib_ring)

theorem m_ne (c ih : R) (hc : O.nn c) (hc0 : c ≠ K.zero) (h1 : K.mul c ih = K.one)
    (h2 : O.nn (K.add K.one (K.neg (K.add c c)))) :
    K.mul (K.add c c) (K.add K.one (K.neg c)) ≠ K.zero := fun e => by
  have o1 := one_ne_of K c ih hc0 h1
  have n1 : O.nn K.one := RatModel.nn_one' K O.toCone
  cases O.noZD _ _ e with
  | inl e1 =>
    exact hc0 (nn_sum_zero K O c c hc hc e1)
  | inr e2 =>
    have ec : c = K.one := calc c = K.add c (K.add K.one (K.neg c)) := by rw [e2]; lib_ring
      _ = K.one := by lib_ring
    rw [ec] at h2
    have h2' : O.nn (K.neg K.one) := by
      have t : K.add K.one (K.neg (K.add K.one K.one)) = K.neg K.one := by lib_ring
      rw [← t]
      exact h2
    exact o1 (nn_sum_zero K O K.one (K.neg K.one) n1 h2' (by lib_ring))

/-- **The one-step energy bound in iteration form.** -/
theorem step_h (c ih E E' Q : R) (hc : O.nn c) (hc0 : c ≠ K.zero) (h1 : K.mul c ih = K.one)
    (h2 : O.nn (K.add K.one (K.neg (K.add c c)))) (hE : O.nn E) (hQ : O.nn Q)
    (H : Le K O.toCone (K.mul (K.add c c) E')
      (K.add (K.add (K.mul (K.add c c) E) (K.mul (K.mul c c) (K.add (K.add E' E') (K.add E E)))) Q)) :
    Le K O.toCone E' (K.add (K.mul (K.add K.one (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) c)) E)
      (K.mul Q ih)) := by
  obtain ⟨d, hd, e0⟩ := H
  have hQb : Q = K.mul c (K.mul Q ih) := calc Q = K.mul Q (K.mul c ih) := by rw [h1]; lib_ring
    _ = _ := by lib_ring
  have hb : O.nn (K.mul Q ih) := by
    have t : O.nn (K.mul (K.mul ih ih) Q) := O.nn_mul _ _ (O.nn_sq ih) hQ
    have hih : K.mul Q ih = K.mul c (K.mul (K.mul ih ih) Q) := calc
      K.mul Q ih = K.mul (K.mul Q ih) (K.mul c ih) := by rw [h1]; lib_ring
      _ = _ := by lib_ring
    rw [hih]
    exact O.nn_mul _ _ hc t
  generalize K.mul Q ih = b at hQb hb ⊢
  rw [hQb] at e0
  have h1c : O.nn (K.add K.one (K.neg c)) := nn_eq' K O (by lib_ring) (O.nn_add _ _ h2 hc)
  have hM : O.nn (K.mul (K.add c c) (K.add K.one (K.neg c))) := O.nn_mul _ _ (O.nn_add _ _ hc hc) h1c
  have hX : O.nn (K.add (K.add (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul c c))
      (K.add K.one (K.neg (K.add c c)))) E) (K.mul (K.add K.one (K.neg (K.add c c))) (K.mul c b))) d) :=
    O.nn_add _ _ (O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ (O.nn_add _ _
      (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (O.nn_add _ _ (RatModel.nn_one' K O.toCone)
      (RatModel.nn_one' K O.toCone))) (O.nn_sq c)) h2) hE) (O.nn_mul _ _ h2 (O.nn_mul _ _ hc hb))) hd
  have hMZ : O.nn (K.mul (K.mul (K.add c c) (K.add K.one (K.neg c)))
      (K.add (K.add (K.mul (K.add K.one (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) c)) E) b)
        (K.neg E'))) := by
    have eq : K.mul (K.mul (K.add c c) (K.add K.one (K.neg c)))
        (K.add (K.add (K.mul (K.add K.one (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) c)) E) b)
          (K.neg E'))
        = K.add (K.add (K.add (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul c c))
            (K.add K.one (K.neg (K.add c c)))) E) (K.mul (K.add K.one (K.neg (K.add c c))) (K.mul c b))) d)
          (K.add (K.add (K.add (K.mul (K.add c c) E) (K.mul (K.mul c c) (K.add (K.add E' E') (K.add E E))))
            (K.mul c b)) (K.neg (K.add (K.mul (K.add c c) E') d))) := by lib_ring
    rw [eq, ← e0]
    exact nn_eq' K O (by lib_ring) hX
  have hZ := YoungM.pos_cancel K O _ _ hM (m_ne K O c ih hc hc0 h1 h2) hMZ
  exact ⟨_, hZ, by lib_ring⟩

end

end EnergyStepH

#print axioms EnergyStepH.nn_eq'
#print axioms EnergyStepH.one_ne_of
#print axioms EnergyStepH.m_ne
#print axioms EnergyStepH.step_h
