/-
  ns/MfieldReal.lean — T37 goal NS-CN1c-9e4j (3j3) (the hypothesis hPar of ns/GridStepE.cn_step for the half-box
  basis): the midpoint field mfield R nu tau a s of ns/CNZero is real when s and a are real (the nonlinear term
  is real, ns/NonlinReal) and divergence free on the box when s and a are (the nonlinear term is a projection,
  ns/ProjDiv); so ns/BesselHalf.bessel_half_q applies to it. With s = sfield (bE (HB R)) c (nb (HB R)) (real and
  divergence free, ns/HalfGB) this is hPar for every coefficient vector c, given real divergence-free data a.
    vconj_vadd, vconj_vsc, c_add0, c_sc0, kdot_neg   small facts
    mfield_real      mfield of real s, a is real
    mfield_div       mfield of s, a divergence free at a box mode is divergence free there
    hpar_half        hPar for the half-box basis
  Lean 4 core plus ns/BesselHalf, ns/NonlinReal, ns/ProjDiv, ns/Nonlin2S. Proofs by hand.
-/
import ns.BesselHalf
import ns.NonlinReal
import ns.ProjDiv
import ns.Nonlin2S

namespace MfieldReal
open LibRat LibRing GalerkinQ GalerkinCN FlatV CNZero DualSum HalfE HalfGram HalfGB AcuteSum BesselHalf NonlinReal
  ProjDiv ProjReal

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem g3 (x y : Q) : N (A x y) = A (N x) (N y) := by lib_ring

theorem vconj_vadd (a b : V) : vconj (vadd a b) = vadd (vconj a) (vconj b) :=
  v_ext _ _ rfl (g3 _ _) rfl (g3 _ _) rfl (g3 _ _)

theorem vconj_vsc (r : Q) (a : V) : vconj (vsc r a) = vsc r (vconj a) :=
  v_ext _ _ rfl (g2 _ _) rfl (g2 _ _) rfl (g2 _ _)

theorem z0 : A ratR.zero ratR.zero = ratR.zero := by lib_ring

theorem m0 (r : Q) : M r ratR.zero = ratR.zero := by lib_ring

theorem c_add0 : cadd cz cz = cz := cx_ext z0 z0

theorem c_sc0 (r : Q) : csc r cz = cz := cx_ext (m0 r) (m0 r)

theorem kdot_neg (k : K3) (a : V) : kdot k (vneg a) = csc (negQ oneQ) (kdot k a) := Nonlin2S.kdot_sc k _ a

/-- **The midpoint field of real fields is real.** -/
theorem mfield_real (R : Nat) (ν h : Q) (a s : K3 → V) (hs : ∀ k, vconj (s k) = s (kneg k))
    (ha : ∀ k, vconj (a k) = a (kneg k)) (k : K3) :
    vconj (mfield R ν h a s k) = mfield R ν h a s (kneg k) := by
  show vconj (vadd (vadd (s k) (vneg (a k))) (vneg (vsc (mulQ halfQ h) (vadd (nonlin R s k)
      (vneg (vsc (mulQ ν (k2 k)) (s k)))))))
    = vadd (vadd (s (kneg k)) (vneg (a (kneg k)))) (vneg (vsc (mulQ halfQ h) (vadd (nonlin R s (kneg k))
      (vneg (vsc (mulQ ν (k2 (kneg k))) (s (kneg k)))))))
  rw [← hs k, ← ha k, nonlin_real R s hs k, k2_neg k]
  repeat (first | rw [vconj_vadd] | rw [vconj_vneg] | rw [vconj_vsc])

/-- **The midpoint field is divergence free at a box mode where s and a are.** -/
theorem mfield_div (R : Nat) (ν h : Q) (a s : K3 → V) (k : K3) (hb : inBox R k = true)
    (hs : kdot k (s k) = cz) (ha : kdot k (a k) = cz) : kdot k (mfield R ν h a s k) = cz := by
  have hN : kdot k (nonlin R s k) = cz :=
    (kdot_neg k _).trans ((congrArg (csc (negQ oneQ)) (proj_div_box R k hb _)).trans (c_sc0 _))
  show kdot k (vadd (vadd (s k) (vneg (a k))) (vneg (vsc (mulQ halfQ h) (vadd (nonlin R s k)
      (vneg (vsc (mulQ ν (k2 k)) (s k))))))) = cz
  repeat (first | rw [Nonlin2.kdot_add] | rw [kdot_neg] | rw [Nonlin2S.kdot_sc])
  rw [hN, hs, ha]
  repeat (first | rw [c_sc0] | rw [c_add0])

/-- **hPar of cn_step for the half-box basis** (real divergence-free data a). -/
theorem hpar_half (R : Nat) (ν τ : Q) (a : K3 → V) (haR : ∀ k, vconj (a k) = a (kneg k))
    (haD : ∀ k, inBox R k = true → kdot k (a k) = cz) (c : Nat → Q) :
    ratPos.nn (A (sumQ (fun q => M (dual (box R) (mfield R ν τ a (sfield (bE (HB R)) c (nb (HB R)))) (bE (HB R)) q)
          (dual (box R) (mfield R ν τ a (sfield (bE (HB R)) c (nb (HB R)))) (bE (HB R)) q)) (nb (HB R)))
      (N (qsum (box R) (fun k => vnorm2 (mfield R ν τ a (sfield (bE (HB R)) c (nb (HB R))) k))))) :=
  bessel_half_q R _
    (fun k => mfield_real R ν τ a _ (fun k' => hR_half R (nb (HB R)) c k') haR k)
    (fun k hb => mfield_div R ν τ a _ k hb (hdiv_half R (nb (HB R)) c k) (haD k hb))

end MfieldReal

#print axioms MfieldReal.g3
#print axioms MfieldReal.vconj_vadd
#print axioms MfieldReal.vconj_vsc
#print axioms MfieldReal.z0
#print axioms MfieldReal.m0
#print axioms MfieldReal.c_add0
#print axioms MfieldReal.c_sc0
#print axioms MfieldReal.kdot_neg
#print axioms MfieldReal.mfield_real
#print axioms MfieldReal.mfield_div
#print axioms MfieldReal.hpar_half
