/-
  lang/LegendreRigid — LGL Shimura step, piece E10 (rigidity of full level-2 structure on the Legendre family). An
  isomorphism of curves y^2 = x^3 + a_2 x^2 + a_4 x + a_6 is a translation followed by a scaling,
      ι_(u,r) = φ_u ∘ τ_r : (x, y) ↦ (u^2 (x − r), u^3 y)            (iso; group isomorphisms by lang/ChordShift,
                                                                    lang/ChordScale)
  If ι_(u,r) carries the level-2 structure (T_0, T_1, T_λ) of E_λ to (T_0, T_1, T_μ) of E_μ (lang/LegendreLevel2),
  then r = 0, u^2 = 1 and μ = λ (rigid). Conversely when u^2 = 1 the map ι_(u,0) fixes every 2-torsion point (e, 0)
  (fix_two) and maps the curve to itself (same_curve), and ι_(−1,0) is the negation of the group law (sc_neg). So
  the only automorphisms respecting full level-2 structure act trivially on E[2] and the λ-line is a fine moduli
  space for (E, level 2) up to ±1.
    iso, rigid, sc_neg, fix_two, same_curve
  Lean 4 core plus lang/ChordScale, lang/ChordShift; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordScale
import lang.ChordShift

namespace LegendreRigid

open DetChain LibRing ChordThird ChordGroup ChordScale ChordShift

section
variable {R : Type} (K : CRing R)

/-- ι_(u,r) = φ_u ∘ τ_r. -/
def iso (u r : R) (P : Pt R) : Pt R := sc K u (sh K r P)

/-- **level-2 rigidity:** T_0 ↦ T_0, T_1 ↦ T_1, T_λ ↦ T_μ force r = 0, u^2 = 1, μ = λ. -/
theorem rigid (u v r l m : R) (huv : K.mul u v = K.one)
    (h0 : K.mul (K.mul u u) (K.add K.zero (K.neg r)) = K.zero)
    (h1 : K.mul (K.mul u u) (K.add K.one (K.neg r)) = K.one)
    (hl : K.mul (K.mul u u) (K.add l (K.neg r)) = m) :
    r = K.zero ∧ K.mul u u = K.one ∧ m = l := by
  have hr : r = K.zero := by
    have k : K.mul (K.mul (K.mul u u) (K.mul v v)) r
        = K.neg (K.mul (K.mul v v) (K.mul (K.mul u u) (K.add K.zero (K.neg r)))) := by lib_ring
    rw [h2 K u v huv, h0] at k
    calc r = K.mul K.one r := by lib_ring
      _ = K.neg (K.mul (K.mul v v) K.zero) := k
      _ = K.zero := by lib_ring
  have hu : K.mul u u = K.one := by
    have k : K.mul u u = K.mul (K.mul u u) (K.add K.one (K.neg r)) := by
      rw [hr]
      lib_ring
    rw [k]
    exact h1
  have hm : m = l := by
    rw [← hl, hr, hu]
    lib_ring
  exact ⟨hr, hu, hm⟩

/-- ι_(−1,0) is the negation. -/
theorem sc_neg : ∀ P : Pt R, sc K (K.neg K.one) P = pneg K P
  | Pt.O => rfl
  | Pt.A x y => by
    show Pt.A (K.mul (K.mul (K.neg K.one) (K.neg K.one)) x)
        (K.mul (K.mul (K.neg K.one) (K.mul (K.neg K.one) (K.neg K.one))) y) = Pt.A x (K.neg y)
    exact ptA_eq2 _ _ _ _ (by lib_ring) (by lib_ring)

/-- u^2 = 1: the 2-torsion points (e, 0) are fixed. -/
theorem fix_two (u e : R) (hu : K.mul u u = K.one) : sc K u (Pt.A e K.zero) = Pt.A e K.zero := by
  show Pt.A (K.mul (K.mul u u) e) (K.mul (K.mul u (K.mul u u)) K.zero) = Pt.A e K.zero
  exact ptA_eq2 _ _ _ _ (by rw [hu]; lib_ring) (by lib_ring)

/-- u^2 = 1: the scaled curve is the same curve. -/
theorem same_curve (u a2 a4 a6 : R) (hu : K.mul u u = K.one) :
    K.mul (K.mul u u) a2 = a2 ∧ K.mul (K.mul (K.mul u u) (K.mul u u)) a4 = a4
      ∧ K.mul (K.mul (K.mul u (K.mul u u)) (K.mul u (K.mul u u))) a6 = a6 := by
  have e6 : K.mul (K.mul (K.mul u (K.mul u u)) (K.mul u (K.mul u u))) a6
      = K.mul (K.mul (K.mul u u) (K.mul (K.mul u u) (K.mul u u))) a6 := by lib_ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hu]
    lib_ring
  · rw [hu]
    lib_ring
  · rw [e6, hu]
    lib_ring

end

end LegendreRigid

#print axioms LegendreRigid.iso
#print axioms LegendreRigid.rigid
#print axioms LegendreRigid.sc_neg
#print axioms LegendreRigid.fix_two
#print axioms LegendreRigid.same_curve
