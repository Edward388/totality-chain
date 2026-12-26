/-
  lang/LegendreSmooth — LGL Shimura step, piece E10 (the level-2 moduli is the λ-line minus {0, 1}). Over any
  commutative ring, the discriminant factor Dj(λ) = λ^2 (λ − 1)^2 of the Legendre curve (Δ = 16 Dj, lang/LegendreDisc)
  is a unit exactly when λ and λ − 1 are units:
      λ a = 1, (λ − 1) b = 1  ⇒  Dj(λ) (a b)^2 = 1                              (dj_unit)
      Dj(λ) e = 1  ⇒  λ (λ (λ − 1)^2 e) = 1  and  (λ − 1)(λ^2 (λ − 1) e) = 1        (lam_unit, lam1_unit)
  and then the three 2-torsion points (0,0), (1,0), (λ,0) are pairwise distinct modulo every prime: the differences
  0 − 1, 0 − λ, 1 − λ are units (diff_units). This is the fine moduli space Y(2) = Spec Z[1/2][λ, 1/(λ(λ − 1))].
    dj_unit, lam_unit, lam1_unit, diff_units
  Lean 4 core plus lang/LegendreJ; proofs by hand (lib_ring), no axioms.
-/
import lang.LegendreJ

namespace LegendreSmooth

open DetChain LibRing LegendreJ

section
variable {R : Type} (K : CRing R)

theorem dj_unit (l a b : R) (ha : K.mul l a = K.one) (hb : K.mul (K.add l (K.neg K.one)) b = K.one) :
    K.mul (Dj K l) (K.mul (K.mul a b) (K.mul a b)) = K.one := by
  show K.mul (K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))) (K.mul (K.mul a b) (K.mul a b)) = K.one
  have e : K.mul (K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))) (K.mul (K.mul a b) (K.mul a b))
      = K.mul (K.mul (K.mul l a) (K.mul l a)) (K.mul (K.mul (K.add l (K.neg K.one)) b) (K.mul (K.add l (K.neg K.one)) b)) := by
    lib_ring
  rw [e, ha, hb]
  lib_ring

theorem lam_unit (l e : R) (h : K.mul (Dj K l) e = K.one) :
    K.mul l (K.mul (K.mul l (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))) e) = K.one := by
  refine Eq.trans ?_ h
  show K.mul l (K.mul (K.mul l (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))) e)
    = K.mul (K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))) e
  lib_ring

theorem lam1_unit (l e : R) (h : K.mul (Dj K l) e = K.one) :
    K.mul (K.add l (K.neg K.one)) (K.mul (K.mul (K.mul l l) (K.add l (K.neg K.one))) e) = K.one := by
  refine Eq.trans ?_ h
  show K.mul (K.add l (K.neg K.one)) (K.mul (K.mul (K.mul l l) (K.add l (K.neg K.one))) e)
    = K.mul (K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))) e
  lib_ring

/-- **the 2-torsion x-coordinates 0, 1, λ have unit differences when Dj(λ) is a unit.** -/
theorem diff_units (l e : R) (h : K.mul (Dj K l) e = K.one) :
    K.mul (K.add K.zero (K.neg K.one)) (K.neg K.one) = K.one ∧
    K.mul (K.add K.zero (K.neg l)) (K.neg (K.mul (K.mul l (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))) e)) = K.one ∧
    K.mul (K.add K.one (K.neg l)) (K.neg (K.mul (K.mul (K.mul l l) (K.add l (K.neg K.one))) e)) = K.one := by
  refine And.intro ?_ (And.intro ?_ ?_)
  · lib_ring
  · refine Eq.trans ?_ (lam_unit K l e h)
    lib_ring
  · refine Eq.trans ?_ (lam1_unit K l e h)
    lib_ring

end

end LegendreSmooth

#print axioms LegendreSmooth.dj_unit
#print axioms LegendreSmooth.lam_unit
#print axioms LegendreSmooth.lam1_unit
#print axioms LegendreSmooth.diff_units
