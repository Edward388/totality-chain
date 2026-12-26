/-
  ns/Mfield2D.lean — T37 goal G795cnB2-c5 (iii) (hPar for the planar basis): if the data a and the field s are
  two-dimensional (ns/Plane2DS.TwoD: s(q) = k-perp psi(q), psi = 0 off the plane q_3 = 0), the midpoint field
  m = mfield R nu h a s (ns/CNZero) is horizontal on the box and zero off the plane (ns/Plane2DN.nonlin_plane,
  nonlin_off), so with s = sfield (bE2 (H2 R)) c n (two-dimensional by ns/Basis2DT.sfield_twoD) the Bessel
  inequality ns/Bessel2.bessel2_q gives the hypothesis hPar of ns/GridStepEIn.cn_step_in.
    zz_c                 the z entry built from zeros is zero
    nonlin_z             the nonlinear term of a two-dimensional field is horizontal on the box
    mfield_z, mfield_off the midpoint field is horizontal on the box and zero off the plane
    h2_neg, h2_pl        the planar half box has no self-negative modes and lies in the plane
    hpar2                the statement
  Lean 4 core plus ns/Bessel2, ns/MfieldReal, ns/Basis2DT. Proofs by hand.
-/
import ns.Bessel2
import ns.MfieldReal
import ns.Basis2DT

namespace Mfield2D
open LibRat LibRing GalerkinQ CNZero FlatV DualSum HalfGB BoxGood Basis2D Basis2DT Half2GB Bessel2 Plane2DS Plane2DN GalerkinCN AcuteSum
  Triad2D MfieldReal

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem zz_c (c d : Q) :
    cadd (cadd cz (csc (negQ oneQ) cz)) (csc (negQ oneQ) (csc c (cadd cz (csc (negQ oneQ) (csc d cz))))) = cz :=
  ProjDiv.cx_ext
    (show A (A ratR.zero (M (N ratR.one) ratR.zero)) (M (N ratR.one) (M c (A ratR.zero (M (N ratR.one) (M d ratR.zero)))))
      = ratR.zero by lib_ring)
    (show A (A ratR.zero (M (N ratR.one) ratR.zero)) (M (N ratR.one) (M c (A ratR.zero (M (N ratR.one) (M d ratR.zero)))))
      = ratR.zero by lib_ring)

theorem nonlin_z (R : Nat) (s : K3 → V) (ψ : K3 → Cx) (hs : TwoD s ψ) (k : K3) (hb : inBox R k = true) :
    (nonlin R s k).z = cz := by
  cases Int.decEq k.2.2 0 with
  | isTrue e =>
    rw [nonlin_plane R s hs.horiz k (HalfBasis.k_nz R k hb) e]
    all_goals rfl
  | isFalse e =>
    rw [nonlin_off R s (fun q hq => hs.off q hq) k e]
    all_goals rfl

/-- **The midpoint field is horizontal on the box.** -/
theorem mfield_z (R : Nat) (ν h : Q) (a s : K3 → V) (ψa ψs : K3 → Cx) (ha : TwoD a ψa) (hs : TwoD s ψs)
    (k : K3) (hb : inBox R k = true) : (mfield R ν h a s k).z = cz := by
  show cadd (cadd (s k).z (csc (negQ oneQ) (a k).z))
      (csc (negQ oneQ) (csc (mulQ halfQ h) (cadd (nonlin R s k).z (csc (negQ oneQ) (csc (mulQ ν (k2 k)) (s k).z)))))
    = cz
  rw [hs.horiz k, ha.horiz k, nonlin_z R s ψs hs k hb]
  exact zz_c _ _

/-- **The midpoint field is zero off the plane.** -/
theorem mfield_off (R : Nat) (ν h : Q) (a s : K3 → V) (ψa ψs : K3 → Cx) (ha : TwoD a ψa) (hs : TwoD s ψs)
    (k : K3) (e : k.2.2 ≠ 0) : mfield R ν h a s k = vz := by
  show vadd (vadd (s k) (vneg (a k))) (vneg (vsc (mulQ halfQ h) (vadd (nonlin R s k)
      (vneg (vsc (mulQ ν (k2 k)) (s k)))))) = vz
  rw [hs.off k e, ha.off k e, nonlin_off R s (fun q hq => hs.off q hq) k e]
  show (⟨cadd (cadd cz (csc (negQ oneQ) cz)) (csc (negQ oneQ) (csc (mulQ halfQ h)
        (cadd cz (csc (negQ oneQ) (csc (mulQ ν (k2 k)) cz))))),
      cadd (cadd cz (csc (negQ oneQ) cz)) (csc (negQ oneQ) (csc (mulQ halfQ h)
        (cadd cz (csc (negQ oneQ) (csc (mulQ ν (k2 k)) cz))))),
      cadd (cadd cz (csc (negQ oneQ) cz)) (csc (negQ oneQ) (csc (mulQ halfQ h)
        (cadd cz (csc (negQ oneQ) (csc (mulQ ν (k2 k)) cz)))))⟩ : V) = ⟨cz, cz, cz⟩
  rw [zz_c]

theorem h2_neg (R : Nat) (h : K3) (hh : h ∈ H2 R) (e : h = kneg h) : False :=
  have q := half_mem R h (mem_filt planar h (HB R) hh).1
  pos_contra R h q.1 q.2 (by rw [← e]; exact q.2)

theorem h2_pl (R : Nat) (h : K3) (hh : h ∈ H2 R) : h.2.2 = 0 := (h2_mem R h hh).2

/-- **hPar of cn_step_in for the planar basis** (real, divergence-free, two-dimensional data a). -/
theorem hpar2 (R : Nat) (ν τ : Q) (a : K3 → V) (ψa : K3 → Cx) (haR : ∀ k, vconj (a k) = a (kneg k))
    (haD : ∀ k, inBox R k = true → kdot k (a k) = cz) (haT : TwoD a ψa) (c : Nat → Q) :
    ratPos.nn (A (sumQ (fun q => M (dual (box R) (mfield R ν τ a (sfield (bE2 (H2 R)) c (nb2 (H2 R)))) (bE2 (H2 R)) q)
          (dual (box R) (mfield R ν τ a (sfield (bE2 (H2 R)) c (nb2 (H2 R)))) (bE2 (H2 R)) q)) (nb2 (H2 R)))
      (N (qsum (box R) (fun k => vnorm2 (mfield R ν τ a (sfield (bE2 (H2 R)) c (nb2 (H2 R))) k))))) := by
  have hT := sfield_twoD (H2 R) (h2_neg R) (h2_pl R) c (nb2 (H2 R))
  exact bessel2_q R _
    (fun k => mfield_real R ν τ a _ (fun k' => hR_bE2 (H2 R) (h2_neg R) (nb2 (H2 R)) c k') haR k)
    (fun k hb => mfield_div R ν τ a _ k hb (hdiv_bE2 (H2 R) (nb2 (H2 R)) c k) (haD k hb))
    (fun k hb => mfield_z R ν τ a _ ψa _ haT hT k hb)
    (fun k _ e => mfield_off R ν τ a _ ψa _ haT hT k e)

end Mfield2D

#print axioms Mfield2D.zz_c
#print axioms Mfield2D.nonlin_z
#print axioms Mfield2D.mfield_z
#print axioms Mfield2D.mfield_off
#print axioms Mfield2D.h2_neg
#print axioms Mfield2D.h2_pl
#print axioms Mfield2D.hpar2
