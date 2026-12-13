/-
  ym/PwExp — T45C-g5 step 6d(ii): powers of a base a ≥ 1 increase with the exponent (any ordered ring).  Used to
  replace the pair-dependent exponent s ≤ 8 · 24 of the clustering constant of GapWilsonLim by the uniform 8 · 24
  (ym/STouch), for the factors (κ²)^s and (1 + y)^s with κ, 1 + y ≥ 1.
    pw_ge1        a ≥ 1 ⇒ aᵏ ≥ 1
    pw_exp_mono   a ≥ 1, s ≤ S ⇒ a^s ≤ a^S
  Lean 4 core only, no axioms.
-/
import ym.GapWilsonLim
import lib.NatSub

namespace PwExp

open YMChain

section gen
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_ge1 (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.one a) : ∀ k, O.le K.one (LinkIntegral.pwR K a k)
  | 0 => O.le_refl _
  | k + 1 => by
    have ih := pw_ge1 h1 a ha k
    have ha0 : O.le K.zero a := O.le_trans _ _ _ h1 ha
    refine RatioGap.le_of_sub K O _ _ (TMZ.nn_eq K O _ _ ?_
      (TMZ.nn_add K O _ _ (O.mul_nonneg _ _ (TMZ.nn_sub_of_le K O _ _ ih) ha0) (TMZ.nn_sub_of_le K O _ _ ha)))
    show _ = K.add (K.mul (LinkIntegral.pwR K a k) a) (K.neg K.one)
    generalize LinkIntegral.pwR K a k = p
    lib_ring

/-- **a^s ≤ a^S for a ≥ 1 and s ≤ S** -/
theorem pw_exp_mono (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.one a) (s S : Nat) (hs : s ≤ S) :
    O.le (LinkIntegral.pwR K a s) (LinkIntegral.pwR K a S) := by
  have e := LibNatSub.add_sub_of_le hs
  generalize S - s = t at e
  rw [← e, GKS.pwR_add K a s t]
  have hP := GapWilsonLim.pw_nnG K O h1 a (O.le_trans _ _ _ h1 ha) s
  have hQ := pw_ge1 K O h1 a ha t
  refine RatioGap.le_of_sub K O _ _ (TMZ.nn_eq K O _ _ ?_ (O.mul_nonneg _ _ hP (TMZ.nn_sub_of_le K O _ _ hQ)))
  generalize LinkIntegral.pwR K a s = p
  generalize LinkIntegral.pwR K a t = q
  lib_ring

end gen

end PwExp

#print axioms PwExp.pw_ge1
#print axioms PwExp.pw_exp_mono
