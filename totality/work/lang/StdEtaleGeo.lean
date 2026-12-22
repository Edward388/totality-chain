/-
  lang/StdEtaleGeo — LGL Shimura step, piece E1 (geometric points): an étale certificate for R[x]/(f) makes f
  unramified at every point of every base change. For every ring map φ : R → S (found/Mot55.RHom) and every root y
  of φ f in S, the derivative (φ f)'(y) is a unit with inverse (φ b)(y) (unit_at_points, from
  lang/StdEtaleBC.cert_map and lang/StdEtale.deriv_unit), and φ f has no double root in S unless 1 = 0 in S
  (simple_at_points).
    unit_at_points, simple_at_points
  Lean 4 core plus lang/StdEtaleBC; proofs by hand, no axioms.
-/
import lang.StdEtaleBC

namespace StdEtaleGeo

open DetChain LibPoly StdEtale StdEtaleBC
open Found.Mot55 (RHom)

section
variable {R S : Type} (K : CRing R) (L : CRing S) (φ : RHom K L)

/-- **at every root y in S of φ f the derivative (φ f)'(y) is a unit with inverse (φ b)(y).** -/
theorem unit_at_points (f a b : List R) (h : Cert K f a b) (y : S) (h0 : ev L (mapP K L φ f) y = L.zero) :
    L.mul (ev L (mapP K L φ b) y) (ev L (derP L (mapP K L φ f)) y) = L.one :=
  deriv_unit L (mapP K L φ f) (mapP K L φ a) (mapP K L φ b) (cert_map K L φ f a b h) y h0

/-- **φ f has no double root in S unless 1 = 0 in S.** -/
theorem simple_at_points (f a b : List R) (h : Cert K f a b) (y : S) (h0 : ev L (mapP K L φ f) y = L.zero)
    (h1 : ev L (derP L (mapP K L φ f)) y = L.zero) : L.one = L.zero :=
  no_double_root L (mapP K L φ f) (mapP K L φ a) (mapP K L φ b) (cert_map K L φ f a b h) y h0 h1

end

end StdEtaleGeo

#print axioms StdEtaleGeo.unit_at_points
#print axioms StdEtaleGeo.simple_at_points
