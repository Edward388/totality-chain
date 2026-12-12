/-
  hodge/LoDir3.lean — HODGE goal HC-T1c-e4d (onto, lower case, octant reduction): every Gaussian rational u can be
  moved into the first octant {0 ≤ q ≤ p} by conjugation and by the units −i, i, keeping |u|² and transporting unit
  directions: for every d there is d₀ with |d₀|² = |d|², Re(u d₀) = Re(u' d), Im(u d₀)² = Im(u' d)².
    Good, good_refl, good_trans     the transport relation
    good_cj, good_gm                conjugation, multiplication by a unit e (|e|² = 1)
    oct_reduce                      ∀ u, ∃ p q, 0 ≤ q ≤ p, |u|² = p² + q², Good u (p, q)
  Decisions by bleQ on the fixed rational coordinates (hodge/QBle). Lean 4 core plus hodge/LoDir2. Proofs by hand.
-/
import hodge.LoDir2

namespace LoDir3
open Open.HodgeF LibRat Open.RQ P1OctBox QBle LoWedge LoDir2

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Directions for u' transport to directions for u. -/
def Good (u u' : GQ) : Prop :=
  ∀ d : GQ, ∃ d0 : GQ, nd d0 = nd d ∧ rho u d0 = rho u' d ∧ M (iota u d0) (iota u d0) = M (iota u' d) (iota u' d)

theorem good_refl (u : GQ) : Good u u := fun d => ⟨d, rfl, rfl, rfl⟩

theorem good_trans (u v w : GQ) (h1 : Good u v) (h2 : Good v w) : Good u w := fun d => by
  obtain ⟨d1, n1, r1, i1⟩ := h2 d
  obtain ⟨d0, n0, r0, i0⟩ := h1 d1
  exact ⟨d0, n0.trans n1, r0.trans r1, i0.trans i1⟩

theorem good_cj (u : GQ) : Good u (cj u) := fun d => by
  refine ⟨cj d, nd_cj d, rho_cj u d, ?_⟩
  rw [iota_cj]
  generalize iota (cj u) d = I
  lib_ring

theorem good_gm (u e : GQ) (he : nd e = ratR.one) : Good u (gm u e) := fun d => by
  refine ⟨gm e d, ?_, rho_gm u e d, ?_⟩
  · rw [nd_gm, he]
    lib_ring
  · rw [iota_gm]

theorem nd_cj' (u : GQ) : nd (cj u) = nd u := nd_cj u

theorem nd_gm' (u e : GQ) (he : nd e = ratR.one) : nd (gm u e) = nd u := by
  rw [nd_gm, he]
  lib_ring

/-- −i. -/
def mi : GQ := (ratR.zero, N ratR.one)

/-- i. -/
def pi' : GQ := (ratR.zero, ratR.one)

theorem nd_mi : nd mi = ratR.one := by
  show A (M ratR.zero ratR.zero) (M (N ratR.one) (N ratR.one)) = ratR.one
  lib_ring

theorem nd_pi : nd pi' = ratR.one := by
  show A (M ratR.zero ratR.zero) (M ratR.one ratR.one) = ratR.one
  lib_ring

theorem gm_mi (x y : Q) : gm (x, y) mi = (y, N x) := by
  show (A (M x ratR.zero) (N (M y (N ratR.one))), A (M x (N ratR.one)) (M y ratR.zero)) = (y, N x)
  have e1 : A (M x ratR.zero) (N (M y (N ratR.one))) = y := by lib_ring
  have e2 : A (M x (N ratR.one)) (M y ratR.zero) = N x := by lib_ring
  rw [e1, e2]

theorem gm_pi_cj (x y : Q) : gm (cj (x, y)) pi' = (y, x) := by
  show (A (M x ratR.zero) (N (M (N y) ratR.one)), A (M x ratR.one) (M (N y) ratR.zero)) = (y, x)
  have e1 : A (M x ratR.zero) (N (M (N y) ratR.one)) = y := by lib_ring
  have e2 : A (M x ratR.one) (M (N y) ratR.zero) = x := by lib_ring
  rw [e1, e2]

theorem nn_neg_of (y : Q) (h : bleQ zeroQ y = false) : ratPos.nn (N y) := by
  have h1 : ratPos.nn (A ratR.zero (N y)) := QLe.nn_sub_of_le (ble_false h)
  have e : A ratR.zero (N y) = N y := by lib_ring
  rw [e] at h1
  exact h1

theorem nn_of (y : Q) (h : bleQ zeroQ y = true) : ratPos.nn y := by
  have h1 : ratPos.nn (A y (N ratR.zero)) := QLe.nn_sub_of_le (ble_true h)
  have e : A y (N ratR.zero) = y := by lib_ring
  rw [e] at h1
  exact h1

/-- Step C: 0 ≤ x, 0 ≤ y; order the two coordinates. -/
theorem stepC (x y : Q) (hx : ratPos.nn x) (hy : ratPos.nn y) :
    ∃ p q : Q, ratPos.nn q ∧ ratPos.nn (A p (N q)) ∧ nd (x, y) = nd (p, q) ∧ Good (x, y) (p, q) := by
  cases hc : bleQ y x with
  | true => exact ⟨x, y, hy, QLe.nn_sub_of_le (ble_true hc), rfl, good_refl _⟩
  | false =>
    refine ⟨y, x, hx, QLe.nn_sub_of_le (ble_false hc), ?_, ?_⟩
    · show A (M x x) (M y y) = A (M y y) (M x x)
      lib_ring
    · have g := good_trans _ _ _ (good_cj (x, y)) (good_gm (cj (x, y)) pi' nd_pi)
      rw [gm_pi_cj] at g
      exact g

/-- Step B: 0 ≤ y; make x ≥ 0. -/
theorem stepB (x y : Q) (hy : ratPos.nn y) :
    ∃ p q : Q, ratPos.nn q ∧ ratPos.nn (A p (N q)) ∧ nd (x, y) = nd (p, q) ∧ Good (x, y) (p, q) := by
  cases hb : bleQ zeroQ x with
  | true => exact stepC x y (nn_of x hb) hy
  | false =>
    obtain ⟨p, q, h1, h2, h3, h4⟩ := stepC y (N x) hy (nn_neg_of x hb)
    refine ⟨p, q, h1, h2, ?_, ?_⟩
    · rw [← h3, ← gm_mi x y]
      exact (nd_gm' (x, y) mi nd_mi).symm
    · have g := good_gm (x, y) mi nd_mi
      rw [gm_mi] at g
      exact good_trans _ _ _ g h4

/-- **Octant reduction.** -/
theorem oct_reduce (u : GQ) :
    ∃ p q : Q, ratPos.nn q ∧ ratPos.nn (A p (N q)) ∧ nd u = nd (p, q) ∧ Good u (p, q) := by
  cases ha : bleQ zeroQ u.2 with
  | true => exact stepB u.1 u.2 (nn_of u.2 ha)
  | false =>
    obtain ⟨p, q, h1, h2, h3, h4⟩ := stepB u.1 (N u.2) (nn_neg_of u.2 ha)
    refine ⟨p, q, h1, h2, ?_, ?_⟩
    · rw [← h3]
      exact (nd_cj' u).symm
    · exact good_trans _ _ _ (good_cj u) h4

end LoDir3

#print axioms LoDir3.Good
#print axioms LoDir3.good_refl
#print axioms LoDir3.good_trans
#print axioms LoDir3.good_cj
#print axioms LoDir3.good_gm
#print axioms LoDir3.nd_gm'
#print axioms LoDir3.nd_mi
#print axioms LoDir3.nd_pi
#print axioms LoDir3.gm_mi
#print axioms LoDir3.gm_pi_cj
#print axioms LoDir3.nn_neg_of
#print axioms LoDir3.nn_of
#print axioms LoDir3.stepC
#print axioms LoDir3.stepB
#print axioms LoDir3.oct_reduce
