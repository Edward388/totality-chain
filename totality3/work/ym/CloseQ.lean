/-
  ym/CloseQ — T45 / T45C, step CL1: the comparison "true block step against model step" in the form that leaves room for the
  one-loop coefficient and for lattice artefacts of the first steps.
  ym/MKBridge.Close asks that the true step falls at most C t³ behind the model step at every k.  That forces the true
  coefficient of t² to be at least the coefficient of the model.  Here the error may be κ t², half of the model gain, and only
  from a step k0 on.
    CloseQ        for k ≥ k0, below the level T:  m(t_k) − κ t_k² ≤ t_{k+1}
    close_q       Close with C x ≤ κ on [0, T] implies CloseQ with k0 = 0
    gain_q        ModelGain + CloseQ: every step k ≥ k0 below T gains κ t²
    bridge_q      … and the level T is reached after finitely many steps
  The abelian test (a model without gain, as for a free abelian field):
    flat_close    a constant sequence satisfies Close and CloseQ for the model m = id, for every C, κ ≥ 0
    flat_stuck    and it never reaches a level above its start: a comparison alone proves nothing, the gain of the model
                  (which vanishes for an abelian group) is what the bridge uses
    flat_gain     for m = id, ModelGain forces κ x² + κ x² ≤ 0 on [0, T]
  Status: CloseQ for the true 4D block map is open.  This file proves only implications.  Lean 4 core only, no axioms.
-/
import ym.MKBridge

namespace CloseQ

open YMChain QBinom UVRec UVGap MKBridge

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- from the step k0 on, below the level T, the true step is at most κ t² below the model step -/
def CloseQ (κ T : R) (m : R → R) (t : Nat → R) (k0 : Nat) : Prop :=
  ∀ k, k0 ≤ k → O.le (t k) T → O.le (K.add (m (t k)) (K.neg (K.mul κ (K.mul (t k) (t k))))) (t (k + 1))

/-- the cubic comparison is a special case -/
theorem close_q (κ C T : R) (m : R → R) (t : Nat → R) (ht : ∀ k, O.le K.zero (t k)) (hc : Close K O C T m t)
    (hCT : ∀ x, O.le K.zero x → O.le x T → O.le (K.mul C x) κ) : CloseQ K O κ T m t 0 := fun k _ h => by
  have a := to_sub K O _ _ (hc k h)
  have b := O.mul_nonneg _ _ (to_sub K O _ _ (hCT _ (ht k) h)) (O.mul_nonneg _ _ (ht k) (ht k))
  exact of_cert K O _ _ _ (nn_add K O _ _ a b) (by lib_ring)

/-- **every true step from k0 on, below the level T, gains κ t²** -/
theorem gain_q (κ T : R) (m : R → R) (t : Nat → R) (k0 : Nat) (ht : ∀ k, O.le K.zero (t k)) (hg : ModelGain K O κ T m)
    (hc : CloseQ K O κ T m t k0) :
    ∀ k, k0 ≤ k → O.le (t k) T → O.le (K.add (t k) (K.mul κ (K.mul (t k) (t k)))) (t (k + 1)) := fun k hk h =>
  of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (hg _ (ht k) h)) (to_sub K O _ _ (hc k hk h))) (by lib_ring)

/-- **the bridge with the weaker comparison** -/
theorem bridge_q (harch : Arch K O) (κ T : R) (hκ : O.le K.zero κ) (m : R → R) (t : Nat → R) (k0 : Nat)
    (ht : ∀ k, O.le K.zero (t k)) (hne : K.mul κ (K.mul (t k0) (t k0)) ≠ K.zero) (hg : ModelGain K O κ T m)
    (hc : CloseQ K O κ T m t k0) : ∃ n, O.le T (t n) := by
  obtain ⟨n, hn⟩ := reach K O harch κ T hκ (fun k => t (k0 + k)) (ht k0) hne
    (fun k h => gain_q K O κ T m t k0 ht hg hc (k0 + k) (Nat.le_add_right k0 k) h)
  exact ⟨k0 + n, hn⟩

/-- a constant sequence is close to the model without gain -/
theorem flat_close (κ C T c : R) (hκ : O.le K.zero κ) (hC : O.le K.zero C) (hc : O.le K.zero c) :
    Close K O C T (fun x => x) (fun _ => c) ∧ CloseQ K O κ T (fun x => x) (fun _ => c) 0 :=
  ⟨fun _ _ => by
    show O.le (K.add c (K.neg (K.mul C (K.mul (K.mul c c) c)))) c
    exact of_cert K O _ _ _ (O.mul_nonneg _ _ hC (O.mul_nonneg _ _ (O.mul_nonneg _ _ hc hc) hc)) (by lib_ring),
   fun _ _ _ => by
    show O.le (K.add c (K.neg (K.mul κ (K.mul c c)))) c
    exact of_cert K O _ _ _ (O.mul_nonneg _ _ hκ (O.mul_nonneg _ _ hc hc)) (by lib_ring)⟩

/-- **and it never reaches a higher level** -/
theorem flat_stuck (T c : R) (h : ¬ O.le T c) : ¬ ∃ n : Nat, O.le T ((fun _ : Nat => c) n) := fun ⟨_, hn⟩ => h hn

/-- the model without gain has no positive κ -/
theorem flat_gain (κ T : R) (hg : ModelGain K O κ T (fun x => x)) (x : R) (hx : O.le K.zero x) (hT : O.le x T) :
    O.le (K.add (K.mul κ (K.mul x x)) (K.mul κ (K.mul x x))) K.zero := by
  have h : O.le (K.add x (K.add (K.mul κ (K.mul x x)) (K.mul κ (K.mul x x)))) x := hg x hx hT
  exact of_cert K O _ _ _ (to_sub K O _ _ h) (by lib_ring)

end CloseQ

#print axioms CloseQ.close_q
#print axioms CloseQ.gain_q
#print axioms CloseQ.bridge_q
#print axioms CloseQ.flat_close
#print axioms CloseQ.flat_stuck
#print axioms CloseQ.flat_gain
