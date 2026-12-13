/-
  ns/AcuteFix.lean — T37 goal NS-CN1c-5 (no coordinate is cut): let s ∈ [−ρ, ρ]ⁿ be an approximate fixed point of
  the clamped map, |clamp(y_i) − s_i| ≤ L with y = s − λP(s), satisfying the λ-scaled acute condition
  2(λP(s), s) ≥ λ(|s|² − A) (A = |a|²). If the box is large, λ((ρ − L)² − A) ≥ 2nLρ + e with e > 0, then no
  coordinate is cut, so |λP_i(s)| = |y_i − s_i| ≤ L for every i < n (ns/ClampFix, ns/AcuteSum, ns/AcuteBox).
    term_bound   2(s_i − y_i)s_i ≤ 2Lρ for each coordinate
    all_free     the statement
  Lean 4 core plus ns/ClampFix, ns/AcuteSum, ns/AcuteBox. Proofs by hand.
-/
import ns.ClampFix
import ns.AcuteSum
import ns.AcuteBox

namespace AcuteFix
open LibRat LibRing BoxClamp ClampFix AcuteSum AcuteBox

theorem term_bound (ρ L s y : Q) (hL : ratPos.nn L) (hρL : ratPos.nn (ratR.add ρ (ratR.neg L)))
    (hs1 : ratPos.nn (ratR.add s ρ)) (hs2 : ratPos.nn (ratR.add ρ (ratR.neg s)))
    (hL1 : ratPos.nn (ratR.add L (ratR.neg (ratR.add (clampQ ρ y) (ratR.neg s)))))
    (hL2 : ratPos.nn (ratR.add L (ratR.add (clampQ ρ y) (ratR.neg s)))) :
    ratPos.nn (ratR.add (ratR.add (ratR.mul L ρ) (ratR.mul L ρ))
      (ratR.neg (ratR.add (ratR.mul (ratR.add s (ratR.neg y)) s) (ratR.mul (ratR.add s (ratR.neg y)) s)))) := by
  have hρ : ratPos.nn ρ := nn_of_eq (ratPos.nn_add _ _ hρL hL) (by lib_ring)
  rcases coord_fix ρ s y L hs1 hs2 hL1 hL2 hρL with ⟨h1, h2⟩ | ⟨hc, _⟩
  · have ha1 : ratPos.nn (ratR.add L (ratR.neg (ratR.add s (ratR.neg y)))) := nn_of_eq h2 (by lib_ring)
    have ha2 : ratPos.nn (ratR.add L (ratR.add s (ratR.neg y))) := nn_of_eq h1 (by lib_ring)
    have hb2 : ratPos.nn (ratR.add ρ s) := nn_of_eq hs1 (by lib_ring)
    exact prod_bound L ρ _ s ha1 ha2 hs2 hb2
  · have hLρ : ratPos.nn (ratR.mul L ρ) := ratPos.nn_mul _ _ hL hρ
    exact nn_of_eq (ratPos.nn_add _ _ (ratPos.nn_add _ _ hLρ hLρ) (ratPos.nn_add _ _ hc hc)) (by lib_ring)

/-- **At an approximate fixed point in a large box no coordinate is cut.** -/
theorem all_free (n : Nat) (ρ L lam e Asq : Q) (s y : Nat → Q)
    (hL : ratPos.nn L) (hρL : ratPos.nn (ratR.add ρ (ratR.neg L))) (hlam : ratPos.nn lam)
    (he : ratPos.nn e) (hne : e ≠ zeroQ)
    (hs1 : ∀ i, i < n → ratPos.nn (ratR.add (s i) ρ)) (hs2 : ∀ i, i < n → ratPos.nn (ratR.add ρ (ratR.neg (s i))))
    (hL1 : ∀ i, i < n → ratPos.nn (ratR.add L (ratR.neg (ratR.add (clampQ ρ (y i)) (ratR.neg (s i))))))
    (hL2 : ∀ i, i < n → ratPos.nn (ratR.add L (ratR.add (clampQ ρ (y i)) (ratR.neg (s i)))))
    (hac : ratPos.nn (ratR.add (ratR.add
      (ratR.add (sumQ (fun i => ratR.mul (ratR.add (s i) (ratR.neg (y i))) (s i)) n)
        (sumQ (fun i => ratR.mul (ratR.add (s i) (ratR.neg (y i))) (s i)) n))
      (ratR.neg (ratR.mul lam (sumQ (fun i => ratR.mul (s i) (s i)) n)))) (ratR.mul lam Asq)))
    (hgap : ratPos.nn (ratR.add (ratR.add (ratR.add
      (ratR.mul lam (ratR.mul (ratR.add ρ (ratR.neg L)) (ratR.add ρ (ratR.neg L)))) (ratR.neg (ratR.mul lam Asq)))
      (ratR.neg (ratR.add (sumQ (fun _ => ratR.mul L ρ) n) (sumQ (fun _ => ratR.mul L ρ) n)))) (ratR.neg e))) :
    ∀ i, i < n → ratPos.nn (ratR.add L (ratR.neg (ratR.add (y i) (ratR.neg (s i))))) ∧
      ratPos.nn (ratR.add L (ratR.add (y i) (ratR.neg (s i)))) := by
  intro i hi
  rcases coord_fix ρ (s i) (y i) L (hs1 i hi) (hs2 i hi) (hL1 i hi) (hL2 i hi) hρL with h | ⟨_, hc2⟩
  · exact h
  · exfalso
    have hB := sum_le (fun _ => ratR.add (ratR.mul L ρ) (ratR.mul L ρ))
      (fun j => ratR.add (ratR.mul (ratR.add (s j) (ratR.neg (y j))) (s j))
        (ratR.mul (ratR.add (s j) (ratR.neg (y j))) (s j))) n
      (fun j hj => term_bound ρ L (s j) (y j) hL hρL (hs1 j hj) (hs2 j hj) (hL1 j hj) (hL2 j hj))
    rw [sum_double (fun _ => ratR.mul L ρ) n,
      sum_double (fun j => ratR.mul (ratR.add (s j) (ratR.neg (y j))) (s j)) n] at hB
    have hS := sum_ge_one (fun j => ratR.mul (s j) (s j))
      (ratR.mul (ratR.add ρ (ratR.neg L)) (ratR.add ρ (ratR.neg L))) n
      (fun j _ => ratPos.nn_sq (s j)) i hi hc2
    have hR : ratPos.nn (ratR.add (ratR.mul lam (sumQ (fun j => ratR.mul (s j) (s j)) n))
        (ratR.neg (ratR.mul lam (ratR.mul (ratR.add ρ (ratR.neg L)) (ratR.add ρ (ratR.neg L)))))) :=
      nn_of_eq (ratPos.nn_mul _ _ hlam hS) (by lib_ring)
    exact acute_contra (ratR.mul lam (sumQ (fun j => ratR.mul (s j) (s j)) n))
      (sumQ (fun j => ratR.mul (ratR.add (s j) (ratR.neg (y j))) (s j)) n) (ratR.mul lam Asq)
      (sumQ (fun _ => ratR.mul L ρ) n)
      (ratR.mul lam (ratR.mul (ratR.add ρ (ratR.neg L)) (ratR.add ρ (ratR.neg L)))) e hac hB hR hgap he hne

end AcuteFix

#print axioms AcuteFix.term_bound
#print axioms AcuteFix.all_free
