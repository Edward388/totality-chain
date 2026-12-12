/-
  lib/QuarticFactor.lean — T46 shared library (G2128, for agent2 G289f-4h-8): when the quartic
  δ(μw)² = α φ_u² + β φ_t² of ConicQuartic.to_quartic_gen splits, i.e. α = −β c², it is β times a product
  of two binary quadratic forms, with explicit coefficients (the input of ResBound.res_dvd / QuarticSplit.split_gen).
    diff_sq        α = −β c²  ⇒  α X² + β Y² = β (Y − cX)(Y + cX)
    g_sub, g_add   g(p) ∓ c·g(q) = g(p ∓ c q)   (coefficientwise, binary quadratic forms)
    quartic_split  α = −β c²  ⇒  α g(q)(s, r)² + β g(p)(s, r)² = β · g(p − c q)(s, r) · g(p + c q)(s, r)
    quartic_cover  in addition δ W² = α g(q)² + β g(p)²  ⇒  δ W² = β · h₁ · h₂ with h₁, h₂ the two forms above
  Lean 4 core only (lib_int), proofs by hand, no axioms.
-/
import lib.ResBound

namespace LibQuarticFactor
open LibResBound

theorem diff_sq (al be c X Y : Int) (h : al = -(be * (c * c))) :
    al * (X * X) + be * (Y * Y) = be * ((Y - c * X) * (Y + c * X)) := by
  rw [h]; lib_int

theorem g_sub (p1 p2 p3 q1 q2 q3 c s r : Int) :
    g p1 p2 p3 s r - c * g q1 q2 q3 s r = g (p1 - c * q1) (p2 - c * q2) (p3 - c * q3) s r := by
  unfold g; lib_int

theorem g_add (p1 p2 p3 q1 q2 q3 c s r : Int) :
    g p1 p2 p3 s r + c * g q1 q2 q3 s r = g (p1 + c * q1) (p2 + c * q2) (p3 + c * q3) s r := by
  unfold g; lib_int

/-- **A split quartic is β times a product of two binary quadratic forms.** -/
theorem quartic_split (al be c p1 p2 p3 q1 q2 q3 s r : Int) (h : al = -(be * (c * c))) :
    al * (g q1 q2 q3 s r * g q1 q2 q3 s r) + be * (g p1 p2 p3 s r * g p1 p2 p3 s r)
      = be * (g (p1 - c * q1) (p2 - c * q2) (p3 - c * q3) s r * g (p1 + c * q1) (p2 + c * q2) (p3 + c * q3) s r) := by
  rw [diff_sq al be c _ _ h, g_sub, g_add]

/-- the quartic point δW² = αφ_u² + βφ_t² becomes δW² = β·h₁·h₂ -/
theorem quartic_cover (al be de c p1 p2 p3 q1 q2 q3 s r W : Int) (h : al = -(be * (c * c)))
    (hq : de * (W * W) = al * (g q1 q2 q3 s r * g q1 q2 q3 s r) + be * (g p1 p2 p3 s r * g p1 p2 p3 s r)) :
    de * (W * W) = be * (g (p1 - c * q1) (p2 - c * q2) (p3 - c * q3) s r * g (p1 + c * q1) (p2 + c * q2) (p3 + c * q3) s r) := by
  rw [hq]; exact quartic_split al be c p1 p2 p3 q1 q2 q3 s r h

/-- with c = 1 (agent2's congruent-number case α = −β): h₁ = g(p − q), h₂ = g(p + q) -/
theorem quartic_split_one (be p1 p2 p3 q1 q2 q3 s r : Int) :
    -be * (g q1 q2 q3 s r * g q1 q2 q3 s r) + be * (g p1 p2 p3 s r * g p1 p2 p3 s r)
      = be * (g (p1 - 1 * q1) (p2 - 1 * q2) (p3 - 1 * q3) s r * g (p1 + 1 * q1) (p2 + 1 * q2) (p3 + 1 * q3) s r) :=
  quartic_split (-be) be 1 p1 p2 p3 q1 q2 q3 s r (by lib_int)

end LibQuarticFactor

#print axioms LibQuarticFactor.diff_sq
#print axioms LibQuarticFactor.g_sub
#print axioms LibQuarticFactor.g_add
#print axioms LibQuarticFactor.quartic_split
#print axioms LibQuarticFactor.quartic_cover
#print axioms LibQuarticFactor.quartic_split_one
