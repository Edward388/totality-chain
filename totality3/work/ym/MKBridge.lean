/-
  ym/MKBridge — T45 / T45C, step CL1: the bridge from a model block step (Migdal–Kadanoff) to the true block step, as a
  statement with its consequence.  t k ≥ 0 is the inverse coupling after k true block steps (YMChain.block: a coarse link
  is the product of two fine links), m the model step.
    ModelGain κ T m   below the level T the model step gains 2κ t²
    Close C T m t     below T the true step is at most C t³ below the model step
    gain_true         ModelGain + Close + C x ≤ κ on [0, T]  ⇒  every true step below T gains κ t²
    bridge_reach      … and the level T is reached after finitely many steps (ym/UVGap.reach); the errors of the
                      steps taken before add up to at most t_n − t_0 (ym/UVRec.uv_bridge)
  Status: ModelGain for the 4D Migdal–Kadanoff map is the subject of MK-dec (in progress); Close for the true 4D block map
  is open (CL1/B1).  This file proves only the implication.  Lean 4 core only, no axioms.
-/
import ym.UVGap

namespace MKBridge

open YMChain QBinom UVRec UVGap

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the model step gains 2κ t² below the level T -/
def ModelGain (κ T : R) (m : R → R) : Prop :=
  ∀ x, O.le K.zero x → O.le x T → O.le (K.add x (K.add (K.mul κ (K.mul x x)) (K.mul κ (K.mul x x)))) (m x)

/-- below the level T the true step is at most C t³ below the model step -/
def Close (C T : R) (m : R → R) (t : Nat → R) : Prop :=
  ∀ k, O.le (t k) T → O.le (K.add (m (t k)) (K.neg (K.mul C (K.mul (K.mul (t k) (t k)) (t k))))) (t (k + 1))

/-- **every true step below the level T gains κ t²** -/
theorem gain_true (κ C T : R) (m : R → R) (t : Nat → R) (ht : ∀ k, O.le K.zero (t k))
    (hg : ModelGain K O κ T m) (hc : Close K O C T m t) (hCT : ∀ x, O.le K.zero x → O.le x T → O.le (K.mul C x) κ) :
    ∀ k, O.le (t k) T → O.le (K.add (t k) (K.mul κ (K.mul (t k) (t k)))) (t (k + 1)) := fun k h =>
  (step_of_model K O κ C (t k) (m (t k)) (t (k + 1)) _ (ht k) (hg _ (ht k) h) (hc k h) (O.le_refl _) (hCT _ (ht k) h)).2

/-- **the bridge**: the true sequence reaches the level T after finitely many steps -/
theorem bridge_reach (harch : Arch K O) (κ C T : R) (hκ : O.le K.zero κ) (m : R → R) (t : Nat → R)
    (ht : ∀ k, O.le K.zero (t k)) (hne : K.mul κ (K.mul (t 0) (t 0)) ≠ K.zero)
    (hg : ModelGain K O κ T m) (hc : Close K O C T m t) (hCT : ∀ x, O.le K.zero x → O.le x T → O.le (K.mul C x) κ) :
    ∃ n, O.le T (t n) :=
  reach K O harch κ T hκ t (ht 0) hne (gain_true K O κ C T m t ht hg hc hCT)

end MKBridge

#print axioms MKBridge.gain_true
#print axioms MKBridge.bridge_reach
