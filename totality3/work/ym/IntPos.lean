/-
  ym/IntPos — T45, CL1-b2, step 4a: the product Haar integral of SU(2) is positive on polynomials that are ≥ 0 at every
  configuration of RATIONAL UNIT quaternions (no certificate, no sum of squares).
    qv, UC      the matrix entries of the quaternion ρ; configurations of unit quaternions
    int_pos     **F ≥ 0 at the unit configurations of n links ⇒ ∫ F ≥ 0**
    int_mono    F ≤ H at the unit configurations of n links ⇒ ∫ F ≤ ∫ H
  Lean 4 core only, no axioms.
-/
import ym.SphPos
import ym.HaarGenE
import stmt.clay.HaarOKSU2

namespace IntPos

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos

/-- the eight matrix entries of the quaternion ρ -/
def qv (ρ : Nat → Q) : Nat → Q := fun v => evP ρ (quatSub v)

/-- every link is a rational unit quaternion -/
def UC (c : List (Nat → Q)) : Prop := ∀ σ, σ ∈ c → ∃ ρ, n4 ρ = ratR.one ∧ σ = qv ρ

theorem uc_cons (ρ : Nat → Q) (hρ : n4 ρ = ratR.one) (c : List (Nat → Q)) (hc : UC c) : UC (qv ρ :: c) := fun σ hσ => by
  cases hσ with
  | head => exact ⟨ρ, hρ, rfl⟩
  | tail _ h => exact hc σ h

/-- **positivity at the unit configurations is enough** -/
theorem int_pos : ∀ (n : Nat) (F : MP), (∀ c : List (Nat → Q), c.length = n → UC c → ratO.le ratR.zero (evC SU2.N F c)) →
    ratO.le ratR.zero (integN SU2 haarSU2 n F)
  | 0, F, h => by
    rw [integN_zeroC]
    exact h [] rfl (fun _ k => nomatch k)
  | n + 1, F, h => by
    rw [integN_succ]
    refine int_pos n (partC SU2 haarSU2 F) (fun c hc hu => ?_)
    rw [ev_partC SU2 haarSU2 HaarOKSU2.haar_ok]
    refine sph_pos (subst quatSub (specH SU2.N (restV SU2 c) F)) (Open.YangMillsC.MPIdent.vl_subst Open.YangMillsC.MPIdent.vl_quat _) (fun ρ hρ => ?_)
    rw [evP_subst]
    show ratO.le ratR.zero (evP (qv ρ) (specH SU2.N (restV SU2 c) F))
    rw [spec_ev]
    exact h (qv ρ :: c) (congrArg Nat.succ hc) (uc_cons ρ hρ c hu)

/-- **the integral is monotone for the order at the unit configurations** -/
theorem int_mono (n : Nat) (F H : MP) (h : ∀ c : List (Nat → Q), c.length = n → UC c → ratO.le (evC SU2.N F c) (evC SU2.N H c)) :
    ratO.le (integN SU2 haarSU2 n F) (integN SU2 haarSU2 n H) := by
  have p := int_pos n (mpAdd H (mpScale (ratR.neg ratR.one) [] F)) (fun c hc hu => by
    rw [HaarGenE.evC_add SU2, HaarGenE.evC_scale0 SU2]
    refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ (h c hc hu)) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize evC SU2.N F c = x
    generalize evC SU2.N H c = y
    lib_ring)
  rw [HaarGenS.integN_app, HaarGenS.integN_scale] at p
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.add _ (ratR.mul (ratR.neg ratR.one) _) = _
  generalize integN SU2 haarSU2 n F = x
  generalize integN SU2 haarSU2 n H = y
  lib_ring

end IntPos

#print axioms IntPos.int_pos
#print axioms IntPos.int_mono
