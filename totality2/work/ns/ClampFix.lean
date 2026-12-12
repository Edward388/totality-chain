/-
  ns/ClampFix.lean — T37 goal NS-CN1c-5 (one coordinate at an approximate fixed point of the clamped map): for s in
  [−ρ, ρ], y = s − λP(s) and |clamp(y) − s| ≤ L ≤ ρ, either the coordinate is not cut and |y − s| ≤ L, or it is cut
  and then (y − s)·s ≥ 0 (that is λP·s ≤ 0) and s² ≥ (ρ − L)² (ns/BoxClamp.clamp_cases).
    nn_of_eq      nonnegativity across an equation
    coord_fix     the statement
  Lean 4 core plus ns/BoxClamp. Proofs by hand.
-/
import ns.BoxClamp

namespace ClampFix
open LibRat LibRing QBle BoxClamp

theorem nn_of_eq {x y : Q} (h : ratPos.nn x) (e : x = y) : ratPos.nn y := by
  rw [← e]
  exact h

/-- **A coordinate of an approximate fixed point is either free with a small step or cut and pointing in.** -/
theorem coord_fix (ρ s y L : Q)
    (hs1 : ratPos.nn (ratR.add s ρ)) (hs2 : ratPos.nn (ratR.add ρ (ratR.neg s)))
    (hL1 : ratPos.nn (ratR.add L (ratR.neg (ratR.add (clampQ ρ y) (ratR.neg s)))))
    (hL2 : ratPos.nn (ratR.add L (ratR.add (clampQ ρ y) (ratR.neg s))))
    (hρL : ratPos.nn (ratR.add ρ (ratR.neg L))) :
    (ratPos.nn (ratR.add L (ratR.neg (ratR.add y (ratR.neg s)))) ∧ ratPos.nn (ratR.add L (ratR.add y (ratR.neg s)))) ∨
    (ratPos.nn (ratR.mul (ratR.add y (ratR.neg s)) s) ∧
      ratPos.nn (ratR.add (ratR.mul s s) (ratR.neg (ratR.mul (ratR.add ρ (ratR.neg L)) (ratR.add ρ (ratR.neg L)))))) := by
  rcases clamp_cases ρ y with ⟨e, _, _⟩ | ⟨e, hy⟩ | ⟨e, hy⟩
  · rw [e] at hL1 hL2
    exact Or.inl ⟨hL1, hL2⟩
  · -- cut at −ρ: y ≤ −ρ, and |−ρ − s| ≤ L gives −s ≥ ρ − L
    rw [e] at hL2
    have hms : ratPos.nn (ratR.add (ratR.add (ratR.neg s) (ratR.neg (ratR.add ρ (ratR.neg L)))) ratR.zero) :=
      nn_of_eq hL2 (by lib_ring)
    have hneg : ratPos.nn (ratR.neg s) :=
      nn_of_eq (ratPos.nn_add _ _ hms hρL) (by lib_ring)
    have hsy : ratPos.nn (ratR.add s (ratR.neg y)) :=
      nn_of_eq (ratPos.nn_add _ _ hs1 hy) (by lib_ring)
    refine Or.inr ⟨nn_of_eq (ratPos.nn_mul _ _ hsy hneg) (by lib_ring), ?_⟩
    have h2 : ratPos.nn (ratR.add (ratR.neg s) (ratR.add ρ (ratR.neg L))) := ratPos.nn_add _ _ hneg hρL
    exact nn_of_eq (ratPos.nn_mul _ _ hms h2) (by lib_ring)
  · -- cut at ρ: y ≥ ρ, and |ρ − s| ≤ L gives s ≥ ρ − L
    rw [e] at hL1
    have hps : ratPos.nn (ratR.add s (ratR.neg (ratR.add ρ (ratR.neg L)))) := nn_of_eq hL1 (by lib_ring)
    have hpos : ratPos.nn s := nn_of_eq (ratPos.nn_add _ _ hps hρL) (by lib_ring)
    have hys : ratPos.nn (ratR.add y (ratR.neg s)) := nn_of_eq (ratPos.nn_add _ _ hy hs2) (by lib_ring)
    refine Or.inr ⟨ratPos.nn_mul _ _ hys hpos, ?_⟩
    have h2 : ratPos.nn (ratR.add s (ratR.add ρ (ratR.neg L))) := ratPos.nn_add _ _ hpos hρL
    exact nn_of_eq (ratPos.nn_mul _ _ hps h2) (by lib_ring)

end ClampFix

#print axioms ClampFix.nn_of_eq
#print axioms ClampFix.coord_fix
