/-
  ns/RestrStepP.lean — T37 (goal G859c2-s3z-2): ns/RestrStep for a projected force. The force at mode r is Pm r applied
  to N_l(A, A)_r, with Pm r additive (a per-mode projection, as the Leray projection on Fourier modes). The restricted
  field a = A|_N satisfies, at every mode r of l_N,
    restr_step_P   (1 + hνw_r) a'_r = a_r + h (Pm r (N_{l_N}(a, a)_r) + Pm r (E_r)),   E = N_l(A, A) − N_{l_N}(A, A),
  so the projected scheme on l_N with the projected truncation error, as in the unprojected case.
  Lean 4 core plus ns/RestrStep.
-/
import ns.RestrStep

namespace RestrStepP
open DetChain NSChain LibRing FourierGalerkin GalerkinForce ForceBilin ForceTwoScale EnstDiff EnstStep TruncError
  RestrStep

section Gen
variable {R : Type} (K : CRing R) {I : Type}

/-- **The restriction of a projected large-truncation run solves the projected small-truncation scheme up to the
projected truncation error.** -/
theorem restr_step_P (l : List I) (inN : I → Bool) (δ : I → I → I → R) (ι h ν : R) (w : I → R) (k : I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (A : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (w r) (A (t + 1) r) (A t r) (Pm r (Nl K l δ ι k (A t) (A t) r)))
    (t : Nat) (r : I) (hr : inN r = true) :
    Step K h ν (w r) (restr K inN (A (t + 1)) r) (restr K inN (A t) r)
      (add3 K (Pm r (Nl K (l.filter inN) δ ι k (restr K inN (A t)) (restr K inN (A t)) r))
        (Pm r (sub3 K (Nl K l δ ι k (A t) (A t) r) (Nl K (l.filter inN) δ ι k (A t) (A t) r)))) := by
  rw [force_restr K l inN δ ι k (A t) r]
  have e1 : restr K inN (A (t + 1)) r = A (t + 1) r := by show cond (inN r) _ _ = _; rw [hr]; rfl
  have e0 : restr K inN (A t) r = A t r := by show cond (inN r) _ _ = _; rw [hr]; rfl
  rw [e1, e0]
  have hs := hA t r
  generalize Nl K (l.filter inN) δ ι k (A t) (A t) r = Q at hs ⊢
  generalize Nl K l δ ι k (A t) (A t) r = P at hs ⊢
  rw [← hadd r Q (sub3 K P Q)]
  have e : add3 K Q (sub3 K P Q) = P := by
    apply v3_ext
    · show K.add Q.x (K.add P.x (K.neg Q.x)) = P.x; lib_ring
    · show K.add Q.y (K.add P.y (K.neg Q.y)) = P.y; lib_ring
    · show K.add Q.z (K.add P.z (K.neg Q.z)) = P.z; lib_ring
  rw [e]
  exact hs

end Gen

end RestrStepP

#print axioms RestrStepP.restr_step_P
