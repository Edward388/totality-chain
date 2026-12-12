/-
  lang/NormUnit — the Trager norm detects units (LGL P2d-0, T4). For a coordinate system of rank m ≥ 1 for A over S
  (lang/NormAbs) with coord_i(θ^j) = δ_ij for j < m:
      N(1) = 1,   g u = 1 ⇒ N(g) N(u) = 1,   N(g) v = 1 ⇒ g (W ι(v)) = 1.
  So g is a unit of A exactly when N(g) is a unit of S; in particular, if N(g) is not a unit (for instance
  N(g) = 0 over a field S), g has no inverse in A. Applied to A = L[y]/(G) over a field L this turns a zero of
  the norm into a common factor of G and g (Trager norms, compositum step).
    powK_one, norm_one, norm_unit, unit_of_norm
  Lean 4 core plus lang/NormAbs; proofs by hand (lib_ring), no axioms.
-/
import lang.NormAbs

namespace NormUnit

open DetChain
open NormAbs (CoordSys normA pwA norm_mul norm_dvd norm_scalar)
open NormScalar (powK)
open DetMulN (uv)

variable {S A : Type} {KS : CRing S} {KA : CRing A} (C : CoordSys KS KA)

theorem powK_one (KS : CRing S) : ∀ t : Nat, powK KS KS.one t = KS.one
  | 0 => rfl
  | t + 1 => by
    show KS.mul KS.one (powK KS KS.one t) = KS.one
    rw [powK_one KS t, KS.one_mul]

/-- **N(1) = 1.** -/
theorem norm_one (hpw : ∀ i j, j < C.m → C.coord i (pwA C j) = uv KS j i) : normA C KA.one = KS.one := by
  have e := norm_scalar C hpw KS.one
  rw [C.ι.one, powK_one KS C.m] at e
  exact e

/-- **units have unit norms.** -/
theorem norm_unit (hpw : ∀ i j, j < C.m → C.coord i (pwA C j) = uv KS j i) (g u : A) (hu : KA.mul g u = KA.one) :
    KS.mul (normA C g) (normA C u) = KS.one := by
  have e := norm_mul C g u
  rw [hu, norm_one C hpw] at e
  rw [KS.mul_comm]
  exact e.symm

/-- **a unit norm makes g a unit.** -/
theorem unit_of_norm (m' : Nat) (hm : C.m = m' + 1) (g : A) (v : S) (hv : KS.mul (normA C g) v = KS.one) :
    Exists fun w : A => KA.mul g w = KA.one := by
  have ⟨W, hW⟩ := norm_dvd C m' hm g
  refine ⟨KA.mul W (C.ι.f v), ?_⟩
  have e : KA.mul (C.ι.f (normA C g)) (C.ι.f v) = KA.one := by
    rw [← C.ι.mul, hv, C.ι.one]
  rw [hW] at e
  rw [← e]
  lib_ring

end NormUnit

#print axioms NormUnit.powK_one
#print axioms NormUnit.norm_one
#print axioms NormUnit.norm_unit
#print axioms NormUnit.unit_of_norm
