/-
  ns/RestrStep.lean — T37 cycle 1045 (goal G684, piece b1): the restriction of a large-truncation solution solves the
  small-truncation scheme up to the truncation error. For a solution A of the implicit-viscosity scheme on the mode list
  l with force N_l(A, A), and the sub-truncation l_N = l.filter inN, the restricted field a = A|_N satisfies, at every
  mode r of l_N,
    restr_step   (1 + hνw_r) a'_r = a_r + h (N_{l_N}(a, a)_r + E_r),    E = N_l(A, A) − N_{l_N}(A, A),
  using N_{l_N}(a, a) = N_{l_N}(A, A) (TruncError.restr_eq twice, restriction is idempotent).

  Lean 4 core plus ns/TruncError, ns/EnstStep (Step).
-/
import ns.TruncError

namespace RestrStep
open DetChain NSChain LibRing FourierGalerkin GalerkinForce ForceBilin ForceTwoScale EnstDiff EnstStep TruncError

section Gen
variable {R : Type} (K : CRing R) {I : Type}

theorem restr_idem (inN : I → Bool) (u : I → V3 R) (p : I) : restr K inN (restr K inN u) p = restr K inN u p := by
  show cond (inN p) (cond (inN p) (u p) (z3 K)) (z3 K) = cond (inN p) (u p) (z3 K)
  cases inN p <;> rfl

theorem force_restr (l : List I) (inN : I → Bool) (δ : I → I → I → R) (ι : R) (k A : I → V3 R) (r : I) :
    Nl K (l.filter inN) δ ι k (restr K inN A) (restr K inN A) r = Nl K (l.filter inN) δ ι k A A r := by
  rw [restr_eq K l inN δ ι k (restr K inN A) (restr K inN A) r, restr_eq K l inN δ ι k A A r]
  exact ForceLip.Nl_congr K l δ ι k _ _ _ _ r (restr_idem K inN A) (restr_idem K inN A)

theorem restr_step (l : List I) (inN : I → Bool) (δ : I → I → I → R) (ι h ν : R) (w : I → R) (k : I → V3 R)
    (A : Nat → I → V3 R) (hA : ∀ t r, Step K h ν (w r) (A (t + 1) r) (A t r) (Nl K l δ ι k (A t) (A t) r))
    (t : Nat) (r : I) (hr : inN r = true) :
    Step K h ν (w r) (restr K inN (A (t + 1)) r) (restr K inN (A t) r)
      (add3 K (Nl K (l.filter inN) δ ι k (restr K inN (A t)) (restr K inN (A t)) r)
        (sub3 K (Nl K l δ ι k (A t) (A t) r) (Nl K (l.filter inN) δ ι k (A t) (A t) r))) := by
  rw [force_restr K l inN δ ι k (A t) r]
  have e1 : restr K inN (A (t + 1)) r = A (t + 1) r := by show cond (inN r) _ _ = _; rw [hr]; rfl
  have e0 : restr K inN (A t) r = A t r := by show cond (inN r) _ _ = _; rw [hr]; rfl
  rw [e1, e0]
  have hs := hA t r
  generalize Nl K (l.filter inN) δ ι k (A t) (A t) r = Q at hs ⊢
  generalize Nl K l δ ι k (A t) (A t) r = P at hs ⊢
  have ex : K.add Q.x (K.add P.x (K.neg Q.x)) = P.x := by lib_ring
  have ey : K.add Q.y (K.add P.y (K.neg Q.y)) = P.y := by lib_ring
  have ez : K.add Q.z (K.add P.z (K.neg Q.z)) = P.z := by lib_ring
  refine ⟨?_, ?_, ?_⟩
  · show StepC K h ν (w r) _ _ (K.add Q.x (K.add P.x (K.neg Q.x))); rw [ex]; exact hs.1
  · show StepC K h ν (w r) _ _ (K.add Q.y (K.add P.y (K.neg Q.y))); rw [ey]; exact hs.2.1
  · show StepC K h ν (w r) _ _ (K.add Q.z (K.add P.z (K.neg Q.z))); rw [ez]; exact hs.2.2

end Gen

end RestrStep

#print axioms RestrStep.restr_idem
#print axioms RestrStep.force_restr
#print axioms RestrStep.restr_step
