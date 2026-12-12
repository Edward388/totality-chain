/-
  lib/BernPos.lean — T46 shared library (G1876): strict positivity from the Bernstein checks, through a margin:
  if (N + 1)·P − 1 ≥ 0 on the interval then P ≥ 1/(N + 1) > 0 there.

    margin a N         the list of (N + 1)·P − 1
    pev_margin         pev (margin a N) x = (N + 1)·P(x) − 1
    pos_of_margin      0 ≤ (N + 1)P − 1 ⇒ 0 ≤ P ∧ P ≠ 0
    pos_unit, pos_ivl, pos_sub     strict positivity on [0, 1], on L/q ≤ x ≤ (L + s)/q, and with bisection
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernSub

namespace LibBernPos
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernSub

def margin (a : List Int) (N : Nat) : List Int := addL (smul (Int.ofNat (N + 1)) a) [-1]

variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

theorem pev_margin (a : List Int) (N : Nat) (x : R) :
    pev K (margin a N) x = K.add (K.mul (castN K (N + 1)) (pev K a x)) (K.neg K.one) := by
  unfold margin
  rw [pev_addL, pev_smul]
  show K.add (K.mul (castN K (N + 1)) (pev K a x)) (K.add (castZ K (Int.negSucc 0)) (K.mul x K.zero)) = _
  show K.add _ (K.add (K.neg (K.add K.one K.zero)) (K.mul x K.zero)) = _
  generalize K.mul (castN K (N + 1)) (pev K a x) = A; lib_ring

include h10 in
/-- **0 ≤ (N + 1)P − 1 ⇒ 0 ≤ P and P ≠ 0.** -/
theorem pos_of_margin (P : R) (N : Nat) (h : O.le K.zero (K.add (K.mul (castN K (N + 1)) P) (K.neg K.one))) :
    O.le K.zero P ∧ P ≠ K.zero := by
  have h1 := LibLCHeat.zero_le_one K O
  have hc := LibLCHeat.castN_nonneg K O (N + 1)
  have hc0 := castN_succ_ne K O h10 N
  have e := O.add_le_add _ _ _ _ h h1
  rw [show K.add K.zero K.zero = K.zero by lib_ring,
    show K.add (K.add (K.mul (castN K (N + 1)) P) (K.neg K.one)) K.one = K.mul (castN K (N + 1)) P by
      generalize K.mul (castN K (N + 1)) P = A; lib_ring] at e
  refine ⟨cancel_nn K O _ _ hc hc0 e, fun hP => ?_⟩
  rw [hP, show K.add (K.mul (castN K (N + 1)) K.zero) (K.neg K.one) = K.neg K.one by
    generalize castN K (N + 1) = c; lib_ring] at h
  have e2 := O.add_le_add _ _ _ _ h (O.le_refl K.one)
  rw [show K.add K.zero K.one = K.one by lib_ring, show K.add (K.neg K.one) K.one = K.zero by lib_ring] at e2
  exact h10 (O.le_antisymm _ _ e2 h1)

include h10 in
/-- **Strict positivity on [0, 1].** -/
theorem pos_unit (a : List Int) (N r : Nat) (hl : allNN (elevN r (bern (margin a N))) = true) (x : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x))) :
    O.le K.zero (pev K a x) ∧ pev K a x ≠ K.zero := by
  have h := bern_unit_elev K O r _ hl x hx hx1
  rw [pev_margin] at h
  exact pos_of_margin K O h10 _ N h

include h10 in
/-- **Strict positivity on L/q ≤ x ≤ (L + s)/q.** -/
theorem pos_ivl (a : List Int) (N qn sn : Nat) (L : Int) (r : Nat)
    (hl : allNN (elevN r (bern (ivl (margin a N) (Int.ofNat (qn + 1)) L (Int.ofNat (sn + 1))))) = true) (x : R)
    (hlo : O.le K.zero (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L))))
    (hhi : O.le K.zero (K.add (K.add (castZ K L) (castN K (sn + 1))) (K.neg (K.mul (castN K (qn + 1)) x)))) :
    O.le K.zero (pev K a x) ∧ pev K a x ≠ K.zero := by
  have h := bern_ivl K O h10 _ qn sn L r hl x hlo hhi
  rw [pev_margin] at h
  exact pos_of_margin K O h10 _ N h

include h10 in
/-- **Strict positivity on [0, 1] with bisection depth k.** -/
theorem pos_sub (a : List Int) (N r k : Nat) (hl : subOK (margin a N) r k 0 1 = true) (x : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x))) :
    O.le K.zero (pev K a x) ∧ pev K a x ≠ K.zero := by
  have h := sub_unit K O h10 _ r k hl x hx hx1
  rw [pev_margin] at h
  exact pos_of_margin K O h10 _ N h

/-- Example: 16x² − 16x + 5 ≥ 1 on [0, 1] (margin N = 0: 16x² − 16x + 4 = (4x − 2)² ≥ 0 passes at bisection depth 1). -/
example : subOK (margin [5, -16, 16] 0) 0 1 0 1 = true := rfl

include h10 in
theorem demo (x : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x))) :
    O.le K.zero (pev K [5, -16, 16] x) ∧ pev K [5, -16, 16] x ≠ K.zero :=
  pos_sub K O h10 [5, -16, 16] 0 0 1 rfl x hx hx1

end LibBernPos

#print axioms LibBernPos.pev_margin
#print axioms LibBernPos.pos_of_margin
#print axioms LibBernPos.pos_unit
#print axioms LibBernPos.pos_ivl
#print axioms LibBernPos.pos_sub
#print axioms LibBernPos.demo
