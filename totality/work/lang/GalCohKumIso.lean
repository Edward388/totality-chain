/-
  lang/GalCohKumIso — LGL Shimura step E4 (the Kummer class only matters modulo squares). The map
  ψ(u, v) = (u, c v) from R(√(d c^2)) to R(√d) (lang/GalCohH90Q, lang/GalCohQAdd) satisfies
      ψ(a b) = ψ(a) ψ(b),   ψ(a + b) = ψ(a) + ψ(b),   ψ ∘ σ = σ ∘ ψ                                 (iso_mul, iso_add, iso_conj)
  and for c c' = 1 the map (u, v) ↦ (u, c' v) is a two-sided inverse                               (iso_left, iso_right)
  so R(√(d c^2)) ≅ R(√d) as rings with involution: the extension depends only on the class of d in R^×/(R^×)^2
  (lang/GalCohKum2).
    iso_mul, iso_add, iso_conj, iso_left, iso_right
  Lean 4 core plus lang/GalCohQAdd; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohQAdd

namespace GalCohKumIso

open DetChain LibRing GalCohH90Q GalCohQAdd

section
variable {R : Type} (K : CRing R)

/-- **ψ is multiplicative.** -/
theorem iso_mul (d c u v p w : R) :
    (K.add (K.mul u p) (K.mul (K.mul d (K.mul c c)) (K.mul v w)), K.mul c (K.add (K.mul u w) (K.mul v p)))
    = qmul K d (u, K.mul c v) (p, K.mul c w) := by
  have h1 : K.add (K.mul u p) (K.mul (K.mul d (K.mul c c)) (K.mul v w)) = K.add (K.mul u p) (K.mul d (K.mul (K.mul c v) (K.mul c w))) := by lib_ring
  have h2 : K.mul c (K.add (K.mul u w) (K.mul v p)) = K.add (K.mul u (K.mul c w)) (K.mul (K.mul c v) p) := by lib_ring
  rw [h1, h2]
  rfl

/-- **ψ is additive.** -/
theorem iso_add (c u v p w : R) :
    (K.add u p, K.mul c (K.add v w)) = qadd K (u, K.mul c v) (p, K.mul c w) := by
  have h2 : K.mul c (K.add v w) = K.add (K.mul c v) (K.mul c w) := by lib_ring
  rw [h2]
  rfl

/-- **ψ commutes with σ.** -/
theorem iso_conj (c u v : R) : (u, K.mul c (K.neg v)) = qconj K (u, K.mul c v) := by
  have h2 : K.mul c (K.neg v) = K.neg (K.mul c v) := by lib_ring
  rw [h2]
  rfl

theorem iso_left (c ci u v : R) (hc : K.mul c ci = K.one) : (u, K.mul ci (K.mul c v)) = (u, v) := by
  have h2 : K.mul ci (K.mul c v) = K.mul (K.mul c ci) v := by lib_ring
  rw [h2, hc]
  have h3 : K.mul K.one v = v := by lib_ring
  rw [h3]

theorem iso_right (c ci u v : R) (hc : K.mul c ci = K.one) : (u, K.mul c (K.mul ci v)) = (u, v) := by
  have h2 : K.mul c (K.mul ci v) = K.mul (K.mul c ci) v := by lib_ring
  rw [h2, hc]
  have h3 : K.mul K.one v = v := by lib_ring
  rw [h3]

end

end GalCohKumIso

#print axioms GalCohKumIso.iso_mul
#print axioms GalCohKumIso.iso_add
#print axioms GalCohKumIso.iso_conj
#print axioms GalCohKumIso.iso_left
#print axioms GalCohKumIso.iso_right
