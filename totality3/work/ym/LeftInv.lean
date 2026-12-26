/-
  ym/LeftInv — T45, CL1-b2x, step 1: the product Haar integral of SU(2) does not change when every link b is multiplied on the
  left by a rational unit quaternion V_b.  Stated with values: if F at V·c equals F' at c for every configuration c of rational
  unit quaternions, then ∫ F = ∫ F'.
    mom_unit    equal values at the rational unit quaternions ⇒ equal S³ moments
    lm          the product τ ρ of quaternions in coordinates
    mom_shift   one link
    int_shift   **all links**
  Lean 4 core only, no axioms.
-/
import ym.IntPos

namespace LeftInv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos
open Open.YangMillsC.HaarScale Open.YangMillsC.GaussRotS GaussQuat

theorem momP_neg_add (P P' : MP) : momP (mpAdd P (mpScale (ratR.neg ratR.one) [] P')) = ratR.add (momP P) (ratR.neg (momP P')) := by
  refine (HaarLin.momP_app P _).trans ?_
  rw [HaarLin.momP_scale]
  show ratR.add (momP P) (ratR.mul (ratR.neg ratR.one) (momP P')) = _
  lib_ring

theorem ev_neg_add (ρ : Nat → Q) (P P' : MP) : evP ρ (mpAdd P (mpScale (ratR.neg ratR.one) [] P')) = ratR.add (evP ρ P) (ratR.neg (evP ρ P')) := by
  rw [evP_add, evP_scale]
  show ratR.add (evP ρ P) (ratR.mul (ratR.mul (ratR.neg ratR.one) ratR.one) (evP ρ P')) = _
  lib_ring

theorem mom_le (P P' : MP) (hP : MPIdent.VarsLt 4 P) (hP' : MPIdent.VarsLt 4 P') (h : ∀ ρ, n4 ρ = ratR.one → evP ρ P = evP ρ P') :
    ratO.le (momP P') (momP P) := by
  apply UVRec.of_sub ratR ratO
  rw [← momP_neg_add]
  refine sph_pos _ (MPIdent.vl_app hP (MPIdent.vl_scale _ (m := []) (fun _ k => nomatch k) hP')) (fun ρ hρ => ?_)
  rw [ev_neg_add, h ρ hρ]
  exact R2aAbs.leq ratR ratO _ _ (by
    generalize evP ρ P' = x
    lib_ring)

/-- **the values at the unit quaternions determine the moment** -/
theorem mom_unit (P P' : MP) (hP : MPIdent.VarsLt 4 P) (hP' : MPIdent.VarsLt 4 P') (h : ∀ ρ, n4 ρ = ratR.one → evP ρ P = evP ρ P') : momP P = momP P' :=
  ratO.le_antisymm _ _ (mom_le P' P hP' hP (fun ρ hρ => (h ρ hρ).symm)) (mom_le P P' hP hP' h)

/-- the product τ ρ of quaternions in coordinates -/
def lm (τ ρ : Nat → Q) : Nat → Q := fun k => evP ρ (Lsub (qL ratR (τ 0) (τ 1) (τ 2) (τ 3)) k)

theorem wpow_one : ∀ n, wpow ratR ratR.one n = ratR.one
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show ratR.mul ratR.one (wpow ratR ratR.one n) = ratR.one
    rw [wpow_one n]
    lib_ring

theorem sumW_one : ∀ F : MP, sumW ratR.one F = momP F
  | [] => rfl
  | (d, m) :: r => by
    show ratR.add (ratR.mul d (ratR.mul (wpow ratR ratR.one m.length) (momP [(oneQ, m)]))) (sumW ratR.one r) = ratR.add (ratR.mul d (momMono m)) (momP r)
    rw [wpow_one, sumW_one r]
    show ratR.add (ratR.mul d (ratR.mul ratR.one (ratR.add (ratR.mul ratR.one (momMono m)) ratR.zero))) (momP r) = _
    lib_ring

theorem mom_rot (τ : Nat → Q) (hτ : n4 τ = ratR.one) (F : MP) (hF : MPIdent.VarsLt 4 F) :
    momP (subst (Lsub (qL ratR (τ 0) (τ 1) (τ 2) (τ 3))) F) = momP F := by
  have o := qL_orthS ratR (τ 0) (τ 1) (τ 2) (τ 3)
  have n : nrm ratR (τ 0) (τ 1) (τ 2) (τ 3) = ratR.one := by
    rw [← hτ]
    unfold nrm n4
    lib_ring
  rw [n] at o
  exact (momP_subst _ ratR.one o F hF).trans (sumW_one F)

/-- **one link** -/
theorem mom_shift (τ : Nat → Q) (hτ : n4 τ = ratR.one) (P P' : MP) (hP : MPIdent.VarsLt 4 P) (hP' : MPIdent.VarsLt 4 P')
    (h : ∀ ρ, n4 ρ = ratR.one → evP (lm τ ρ) P = evP ρ P') : momP P = momP P' := by
  rw [← mom_rot τ hτ P hP]
  refine mom_unit _ _ (MPIdent.vl_subst (fun k => HaarInv.vl_L _ k) P) hP' (fun ρ hρ => ?_)
  rw [evP_subst]
  exact h ρ hρ

/-- the configuration of a list of quaternions -/
def cf (rs : List (Nat → Q)) : List (Nat → Q) := rs.map qv

/-- link b multiplied on the left by V b, from the link i on -/
def mv (V : Nat → Nat → Q) : Nat → List (Nat → Q) → List (Nat → Q)
  | _, [] => []
  | i, ρ :: rs => lm (V i) ρ :: mv V (i + 1) rs

/-- all quaternions of the list are unit -/
def UL (rs : List (Nat → Q)) : Prop := ∀ ρ, ρ ∈ rs → n4 ρ = ratR.one

theorem ev_part (F : MP) (ρ : Nat → Q) (c : List (Nat → Q)) :
    evP ρ (subst quatSub (specH SU2.N (restV SU2 c) F)) = evC SU2.N F (qv ρ :: c) := by
  rw [evP_subst]
  show evP (qv ρ) (specH SU2.N (restV SU2 c) F) = _
  rw [spec_ev]

/-- equal integrals from equal values at lists of unit quaternions moved by V -/
theorem int_shift (V : Nat → Nat → Q) (hV : ∀ b, n4 (V b) = ratR.one) : ∀ (n i : Nat) (F F' : MP),
    (∀ rs : List (Nat → Q), rs.length = n → UL rs → evC SU2.N F (cf (mv V i rs)) = evC SU2.N F' (cf rs)) →
    integN SU2 haarSU2 n F = integN SU2 haarSU2 n F'
  | 0, i, F, F', h => by
    rw [integN_zeroC, integN_zeroC]
    exact h [] rfl (fun _ k => nomatch k)
  | n + 1, i, F, F', h => by
    rw [integN_succ, integN_succ]
    refine int_shift V hV n (i + 1) (partC SU2 haarSU2 F) (partC SU2 haarSU2 F') (fun rs hl hu => ?_)
    rw [ev_partC SU2 haarSU2 HaarOKSU2.haar_ok, ev_partC SU2 haarSU2 HaarOKSU2.haar_ok]
    refine mom_shift (V i) (hV i) (subst quatSub (specH SU2.N (restV SU2 (cf (mv V (i + 1) rs))) F)) (subst quatSub (specH SU2.N (restV SU2 (cf rs)) F'))
      (MPIdent.vl_subst MPIdent.vl_quat _) (MPIdent.vl_subst MPIdent.vl_quat _) (fun ρ hρ => ?_)
    rw [ev_part, ev_part]
    exact h (ρ :: rs) (congrArg Nat.succ hl) (fun σ hσ => by
      cases hσ with
      | head => exact hρ
      | tail _ k => exact hu σ k)

end LeftInv

#print axioms LeftInv.mom_unit
#print axioms LeftInv.mom_rot
#print axioms LeftInv.mom_shift
#print axioms LeftInv.int_shift
