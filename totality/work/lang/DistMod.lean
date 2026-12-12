/-
  lang/DistMod — distinct conjugates stay distinct modulo a large power of ℓ (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-7a).
  In K[θ] = K[x]/(h) (deg h ≥ 1) the scalars sit in the first coordinate:
      coord_i (ι c) = coef [c] i                                                                    (coord_iota)
      ι c = ι m · w  ⇒  c = m · coord_0 w                                                           (scal_dvd)
  and if x − y has an inverse up to an integer, (x − y) B = ι D + ι m E (e.g. D the norm-type constant of two
  distinct conjugates, B their adjugate, m = ℓ^N), while x ≡ y modulo m, then m divides D:
      x = y + ι m F ∧ (x − y) B = ι D + ι m E  ⇒  D = m · coord_0 (F B − E)                         (dist_dvd)
  So once ℓ^N does not divide D, the layer images of two distinct conjugates differ modulo ℓ^N (DistinctSeq).
    coord_iota, scal_dvd, dist_dvd
  Lean 4 core plus lang/MulMat, lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import lang.MulMat
import lib.RingTac

namespace DistMod

open DetChain
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT mk ext_mk)
open PolQuot (len_trim)
open PolQuotZ (QT qRing qred red red_short)
open AdjRootZ (iota)
open MulMat (coord coord_scal)

section
variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-- **the scalars sit in the first coordinate.** -/
theorem coord_iota (hh : 1 ≤ h.length) (c : R) (i : Nat) : coord K Z h i ((iota K Z h).f c) = coef K [c] i := by
  have hs : (mk K Z [c]).1.length ≤ h.length := Nat.le_trans (len_trim Z.isZ [c]) hh
  show coef K (red K Z h (mk K Z [c])).1 i = _
  rw [red_short K Z h _ hs, ext_mk K Z [c] i]

/-- **ι c ∈ ι m · K[θ] ⇒ m divides c in K.** -/
theorem scal_dvd (hh : 1 ≤ h.length) (c m : R) (w : QT K Z h)
    (e : (iota K Z h).f c = (qRing K Z h).mul ((iota K Z h).f m) w) : c = K.mul m (coord K Z h 0 w) :=
  (coord_iota K Z h hh c 0).symm.trans ((congrArg (coord K Z h 0) e).trans (coord_scal K Z h 0 m w))

/-- **congruent elements with an inverse up to D force m ∣ D.** -/
theorem dist_dvd (hh : 1 ≤ h.length) (x y B F E : QT K Z h) (D m : R)
    (hxy : x = (qRing K Z h).add y ((qRing K Z h).mul ((iota K Z h).f m) F))
    (hB : (qRing K Z h).mul ((qRing K Z h).add x ((qRing K Z h).neg y)) B
      = (qRing K Z h).add ((iota K Z h).f D) ((qRing K Z h).mul ((iota K Z h).f m) E)) :
    D = K.mul m (coord K Z h 0 ((qRing K Z h).add ((qRing K Z h).mul F B) ((qRing K Z h).neg E))) := by
  apply scal_dvd K Z h hh D m
  rw [hxy] at hB
  have e : (iota K Z h).f D
      = (qRing K Z h).add ((qRing K Z h).add ((iota K Z h).f D) ((qRing K Z h).mul ((iota K Z h).f m) E))
          ((qRing K Z h).neg ((qRing K Z h).mul ((iota K Z h).f m) E)) := by lib_ring
  rw [e, ← hB]
  lib_ring

end

end DistMod

#print axioms DistMod.coord_iota
#print axioms DistMod.scal_dvd
#print axioms DistMod.dist_dvd
