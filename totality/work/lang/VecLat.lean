/-
  lang/VecLat — T51 / G4 (b1) at all n, (sw4) part (a), first step: **for v = (α, β) ∈ O², the lattice O v + O J v with
  J(x, y) = (−ȳ, x̄) (the j-action of the j-stability witnesses in lang/JStabRel) is J-stable, and its determinant
  ᾱ α + β̄ β equals N α + N β** — so a vector of H₁-value n spans a j-stable lattice of determinant n.
    J, jj (J² = −1), j_mul (J(c v) = c̄ J v), det_eq
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.JStabRel
import lib.IntRing

namespace VecLat

open Euc11 (en cj)

local notation "𝕆" => Ring11.ring11 LibInt.intR

def J (v : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) := ((𝕆).neg (cj v.2), cj v.1)

def sm (c : Int × Int) (v : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) := ((𝕆).mul c v.1, (𝕆).mul c v.2)

/-- J² = −1. -/
theorem jj (v : (Int × Int) × (Int × Int)) : J (J v) = ((𝕆).neg v.1, (𝕆).neg v.2) := by
  show ((𝕆).neg (cj (cj v.1)), cj ((𝕆).neg (cj v.2))) = ((𝕆).neg v.1, (𝕆).neg v.2)
  rw [JStabRel.cj_cj, JStabRel.cj_neg, JStabRel.cj_cj]

/-- J is conjugate-linear: J(c v) = c̄ J v. -/
theorem j_mul (c : Int × Int) (v : (Int × Int) × (Int × Int)) : J (sm c v) = sm (cj c) (J v) := by
  show ((𝕆).neg (cj ((𝕆).mul c v.2)), cj ((𝕆).mul c v.1))
    = ((𝕆).mul (cj c) ((𝕆).neg (cj v.2)), (𝕆).mul (cj c) (cj v.1))
  rw [JStabRel.cj_mul, JStabRel.cj_mul]
  refine Prod.ext ?_ rfl
  generalize cj c = a
  generalize cj v.2 = b
  exact Prod.ext
    (show -(a.1 * b.1 + -((a.2 * b.2 + a.2 * b.2) + a.2 * b.2)) = a.1 * (-b.1) + -((a.2 * (-b.2) + a.2 * (-b.2)) + a.2 * (-b.2)) by lib_int)
    (show -((a.1 * b.2 + a.2 * b.1) + a.2 * b.2) = (a.1 * (-b.2) + a.2 * (-b.1)) + a.2 * (-b.2) by lib_int)

theorem cj_mul_self (d : Int × Int) : (𝕆).mul (cj d) d = (en d, 0) :=
  Prod.ext
    (show (d.1 + d.2) * d.1 + -(((-d.2) * d.2 + (-d.2) * d.2) + (-d.2) * d.2) = d.1 * d.1 + d.1 * d.2 + 3 * (d.2 * d.2) by
      lib_int)
    (show ((d.1 + d.2) * d.2 + (-d.2) * d.1) + (-d.2) * d.2 = 0 by lib_int)

/-- det [[α, β], [−β̄, ᾱ]] in the form ᾱ α + β̄ β = N α + N β. -/
theorem det_eq (α β : Int × Int) : (𝕆).add ((𝕆).mul (cj α) α) ((𝕆).mul (cj β) β) = (en α + en β, 0) :=
  calc (𝕆).add ((𝕆).mul (cj α) α) ((𝕆).mul (cj β) β) = (𝕆).add (en α, 0) (en β, 0) := by
        rw [cj_mul_self, cj_mul_self]
    _ = (en α + en β, 0) := rfl

end VecLat

#print axioms VecLat.jj
#print axioms VecLat.j_mul
#print axioms VecLat.cj_mul_self
#print axioms VecLat.det_eq
