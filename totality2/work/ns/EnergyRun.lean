/-
  ns/EnergyRun.lean — T37 goal G795cnB-E (the energy part, whole run): over an ordered ring without zero
  divisors, if every step of a sequence E(t) >= 0 satisfies the one-step bound of an approximate Crank-Nicolson
  step with Young parameter h (ns/EnergyStepH form, the same Q >= 0 at every step), then for t + j = m k and
  2 m (4h) <= 1:  E(t) <= 2^k (E(0) + t Q/h)  (ns/EnergyStepH.step_h, ns/EnergyIter.iter_two).
    run_bound    the statement
  Lean 4 core plus ns/EnergyStepH. Proofs by hand.
-/
import ns.EnergyStepH

namespace EnergyRun
open DetChain NSChain DyadicSmallGlobal LibRing EnstGronwall

section
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **The energy bound along a run.** -/
theorem run_bound (c ih Q : R) (E : Nat → R) (hc : O.nn c) (hc0 : c ≠ K.zero) (h1 : K.mul c ih = K.one)
    (h2 : O.nn (K.add K.one (K.neg (K.add c c)))) (hE : ∀ t, O.nn (E t)) (hQ : O.nn Q)
    (H : ∀ t, Le K O.toCone (K.mul (K.add c c) (E (t + 1)))
      (K.add (K.add (K.mul (K.add c c) (E t)) (K.mul (K.mul c c) (K.add (K.add (E (t + 1)) (E (t + 1)))
        (K.add (E t) (E t))))) Q))
    (m k t j : Nat)
    (hm : Le K O.toCone (K.mul (K.add K.one K.one)
      (K.mul (castN K m) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) c))) K.one)
    (ht : t + j = m * k) :
    Le K O.toCone (E t) (K.mul (pwr K (K.add K.one K.one) k) (K.add (E 0) (K.mul (castN K t) (K.mul Q ih)))) := by
  have hb : O.nn (K.mul Q ih) := by
    have hih : K.mul Q ih = K.mul c (K.mul (K.mul ih ih) Q) := calc
      K.mul Q ih = K.mul (K.mul Q ih) (K.mul c ih) := by rw [h1]; lib_ring
      _ = _ := by lib_ring
    rw [hih]
    exact O.nn_mul _ _ hc (O.nn_mul _ _ (O.nn_sq ih) hQ)
  have ha : O.nn (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) c) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))) hc
  exact EnergyIter.iter_two K O E _ (K.mul Q ih) ha hb (hE 0)
    (fun t => EnergyStepH.step_h K O c ih (E t) (E (t + 1)) Q hc hc0 h1 h2 (hE t) hQ (H t)) m k t hm j ht

end

end EnergyRun

#print axioms EnergyRun.run_bound
