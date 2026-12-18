/-
  ns/Plane2DN.lean — T37 goal G795cnB2-c (two-dimensional enstrophy, the nonlinear term keeps the form): for a
  field u with no vertical parts ((u q)_z = 0 for every q), the Galerkin nonlinearity of ns/GalerkinQ at a planar
  box mode k = (k_1, k_2, 0) is of the two-dimensional form of ns/Triad2D,
      nonlin R u k = sperp k (-(psi of the triad sum)),
  and, when u also vanishes off the plane k_3 = 0, the nonlinearity vanishes off the plane. With ns/Plane2D this is
  the closure of the class used by ns/Enst2D under the Crank--Nicolson scheme.
    cmul_cz, vcm_z, term_z   products with a horizontal vector are horizontal
    vsum_z                   sums of horizontal vectors are horizontal
    vneg_sperp               -(psi k-perp) = (-psi) k-perp
    nonlin_plane             the statement at planar modes
    nonlin_off               the statement off the plane
  Lean 4 core plus ns/Plane2D. Proofs by hand.
-/
import ns.Plane2D

namespace Plane2DN
open LibRat LibRing GalerkinQ CrossBasis ModeBesselZ Triad2D Plane2D

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem cmul_cz (c : Cx) : cmul c cz = cz :=
  ProjDiv.cx_ext
    (show A (M c.re ratR.zero) (N (M c.im ratR.zero)) = ratR.zero by lib_ring)
    (show A (M c.re ratR.zero) (M c.im ratR.zero) = ratR.zero by lib_ring)

theorem vcm_z (c : Cx) (v : V) (hv : v.z = cz) : (vcm c v).z = cz := by
  show cmul c v.z = cz
  rw [hv]
  exact cmul_cz c

theorem cadd_cz : cadd cz cz = cz :=
  ProjDiv.cx_ext (show A ratR.zero ratR.zero = ratR.zero by lib_ring)
    (show A ratR.zero ratR.zero = ratR.zero by lib_ring)

/-- **Sums of horizontal vectors are horizontal.** -/
theorem fold_z (f : K3 → V) (hf : ∀ p, (f p).z = cz) : ∀ (l : List K3) (acc : V), acc.z = cz →
    (l.foldl (fun s p => vadd s (f p)) acc).z = cz
  | [], _, h => h
  | p :: l, acc, h => fold_z f hf l (vadd acc (f p)) (by
      show cadd acc.z (f p).z = cz
      rw [h, hf p]
      exact cadd_cz)

theorem vsum_z (l : List K3) (f : K3 → V) (hf : ∀ p, (f p).z = cz) : (vsum l f).z = cz :=
  fold_z f hf l vz rfl

/-- The summand of the nonlinearity. -/
def tm (R : Nat) (u : K3 → V) (k p : K3) : V :=
  if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p)) else vz

theorem term_z (R : Nat) (u : K3 → V) (hz : ∀ q, (u q).z = cz) (k p : K3) : (tm R u k p).z = cz := by
  unfold tm
  cases inBox R (ksub k p) with
  | true => exact vcm_z _ _ (hz _)
  | false => rfl

/-- **-(psi k-perp) = (-psi) k-perp.** -/
theorem vneg_sperp (k : K3) (ψ : Cx) : vneg (sperp k ψ) = sperp k (csc (negQ oneQ) ψ) :=
  CNZero.v_ext _ _
    (show M (N ratR.one) (M (N (qI k.2.1)) ψ.re) = M (N (qI k.2.1)) (M (N ratR.one) ψ.re) by lib_ring)
    (show M (N ratR.one) (M (N (qI k.2.1)) ψ.im) = M (N (qI k.2.1)) (M (N ratR.one) ψ.im) by lib_ring)
    (show M (N ratR.one) (M (qI k.1) ψ.re) = M (qI k.1) (M (N ratR.one) ψ.re) by lib_ring)
    (show M (N ratR.one) (M (qI k.1) ψ.im) = M (qI k.1) (M (N ratR.one) ψ.im) by lib_ring)
    (show M (N ratR.one) ratR.zero = ratR.zero by lib_ring)
    (show M (N ratR.one) ratR.zero = ratR.zero by lib_ring)

/-- **The nonlinearity of a horizontal field at a planar mode is of the two-dimensional form.** -/
theorem nonlin_plane (R : Nat) (u : K3 → V) (hz : ∀ q, (u q).z = cz) (k : K3) (hk : dot3 k k ≠ 0)
    (h3 : k.2.2 = 0) :
    nonlin R u k = sperp k (csc (negQ oneQ) (psiOf k (vsum (box R) (tm R u k)))) := by
  show vneg (proj k (vsum (box R) (tm R u k))) = _
  rw [plane_proj k _ hk h3 (vsum_z _ _ (term_z R u hz k))]
  exact vneg_sperp k _

theorem kdot_vz (k : K3) : kdot k vz = cz :=
  ProjDiv.cx_ext
    (show A (A (M (qI k.1) ratR.zero) (M (qI k.2.1) ratR.zero)) (M (qI k.2.2) ratR.zero) = ratR.zero by lib_ring)
    (show A (A (M (qI k.1) ratR.zero) (M (qI k.2.1) ratR.zero)) (M (qI k.2.2) ratR.zero) = ratR.zero by lib_ring)

theorem cI_cz : cI cz = cz :=
  ProjDiv.cx_ext (show N ratR.zero = ratR.zero by lib_ring) rfl

theorem vcm_vz (c : Cx) : vcm c vz = vz := by
  show (⟨cmul c cz, cmul c cz, cmul c cz⟩ : V) = vz
  rw [cmul_cz]
  rfl

theorem vcm_cz (v : V) : vcm cz v = vz :=
  CNZero.v_ext _ _
    (show A (M ratR.zero v.x.re) (N (M ratR.zero v.x.im)) = ratR.zero by lib_ring)
    (show A (M ratR.zero v.x.im) (M ratR.zero v.x.re) = ratR.zero by lib_ring)
    (show A (M ratR.zero v.y.re) (N (M ratR.zero v.y.im)) = ratR.zero by lib_ring)
    (show A (M ratR.zero v.y.im) (M ratR.zero v.y.re) = ratR.zero by lib_ring)
    (show A (M ratR.zero v.z.re) (N (M ratR.zero v.z.im)) = ratR.zero by lib_ring)
    (show A (M ratR.zero v.z.im) (M ratR.zero v.z.re) = ratR.zero by lib_ring)

theorem fold_vz (f : K3 → V) (hf : ∀ p, f p = vz) : ∀ (l : List K3) (acc : V), acc = vz →
    l.foldl (fun s p => vadd s (f p)) acc = vz
  | [], _, h => h
  | p :: l, acc, h => fold_vz f hf l (vadd acc (f p)) (by
      rw [h, hf p]
      show (⟨cadd cz cz, cadd cz cz, cadd cz cz⟩ : V) = vz
      rw [cadd_cz]
      rfl)

theorem proj_vz (k : K3) : proj k vz = vz := by
  show vadd vz (vneg (kvec k (csc (invQ (k2 k)) (kdot k vz)))) = vz
  rw [kdot_vz]
  exact CNZero.v_ext _ _
    (show A ratR.zero (M (N ratR.one) (M (qI k.1) (M (invQ (k2 k)) ratR.zero))) = ratR.zero by lib_ring)
    (show A ratR.zero (M (N ratR.one) (M (qI k.1) (M (invQ (k2 k)) ratR.zero))) = ratR.zero by lib_ring)
    (show A ratR.zero (M (N ratR.one) (M (qI k.2.1) (M (invQ (k2 k)) ratR.zero))) = ratR.zero by lib_ring)
    (show A ratR.zero (M (N ratR.one) (M (qI k.2.1) (M (invQ (k2 k)) ratR.zero))) = ratR.zero by lib_ring)
    (show A ratR.zero (M (N ratR.one) (M (qI k.2.2) (M (invQ (k2 k)) ratR.zero))) = ratR.zero by lib_ring)
    (show A ratR.zero (M (N ratR.one) (M (qI k.2.2) (M (invQ (k2 k)) ratR.zero))) = ratR.zero by lib_ring)

theorem neg_vz : vneg vz = vz :=
  CNZero.v_ext _ _
    (show M (N ratR.one) ratR.zero = ratR.zero by lib_ring) (show M (N ratR.one) ratR.zero = ratR.zero by lib_ring)
    (show M (N ratR.one) ratR.zero = ratR.zero by lib_ring) (show M (N ratR.one) ratR.zero = ratR.zero by lib_ring)
    (show M (N ratR.one) ratR.zero = ratR.zero by lib_ring) (show M (N ratR.one) ratR.zero = ratR.zero by lib_ring)

theorem sub_ne (a b : Int) (h : a ≠ 0) (hb : b = 0) : a - b ≠ 0 := by
  rw [hb]
  intro e
  apply h
  calc a = a - 0 := by lib_int
    _ = 0 := e

/-- **A field supported on the plane has no nonlinearity off the plane.** -/
theorem nonlin_off (R : Nat) (u : K3 → V) (hp : ∀ q : K3, q.2.2 ≠ 0 → u q = vz) (k : K3) (h3 : k.2.2 ≠ 0) :
    nonlin R u k = vz := by
  have ht : ∀ p, tm R u k p = vz := by
    intro p
    unfold tm
    cases inBox R (ksub k p) with
    | false => rfl
    | true =>
      show vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p)) = vz
      cases Int.decEq p.2.2 0 with
      | isTrue e =>
        rw [hp (ksub k p) (sub_ne k.2.2 p.2.2 h3 e)]
        exact vcm_vz _
      | isFalse e =>
        rw [hp p e, kdot_vz, cI_cz]
        exact vcm_cz _
  show vneg (proj k (vsum (box R) (tm R u k))) = vz
  rw [show vsum (box R) (tm R u k) = vz from fold_vz _ ht (box R) vz rfl, proj_vz]
  exact neg_vz

end Plane2DN

#print axioms Plane2DN.cmul_cz
#print axioms Plane2DN.vcm_z
#print axioms Plane2DN.cadd_cz
#print axioms Plane2DN.fold_z
#print axioms Plane2DN.vsum_z
#print axioms Plane2DN.term_z
#print axioms Plane2DN.vneg_sperp
#print axioms Plane2DN.nonlin_plane
#print axioms Plane2DN.kdot_vz
#print axioms Plane2DN.cI_cz
#print axioms Plane2DN.vcm_vz
#print axioms Plane2DN.vcm_cz
#print axioms Plane2DN.fold_vz
#print axioms Plane2DN.proj_vz
#print axioms Plane2DN.neg_vz
#print axioms Plane2DN.sub_ne
#print axioms Plane2DN.nonlin_off
