/-
  ns/NlDivForm.lean — T37 G795-P, lemma P5b-i (first part): the divergence form of the Galerkin force coefficient.
  On a triad (δ p q r = 1 ⇒ k_q + k_r = −k_p) and for a divergence-free u (u_p·k_p = 0):
      coef(u, p, q, r) = δ ι (u_p·k_q) = −δ ι (u_p·k_r),
  so N_r(u, v) = −ι Σ_{p,q} δ (u_p·k_r) v_q: the derivative sits on the output mode k_r (the discrete
  (u·∇)v = ∇·(v ⊗ u) for div u = 0), the start of the H^(-1) force bound.
    dot_triad    u·k_q = −(u·k_r) when k_q + k_r = −k_p and u·k_p = 0
    coef_div     the statement

  Lean 4 core plus ns/GalerkinForce. Proofs by hand.
-/
import ns.GalerkinForce

namespace NlDivForm
open DetChain NSChain LibRing FourierGalerkin GalerkinForce

section Gen
variable {R : Type} (K : CRing R) {I : Type}

theorem dot_triad (u kp kq kr : V3 R) (ht : add3 K kq kr = neg3 K kp) (hd : dot3 K u kp = K.zero) :
    dot3 K u kq = K.neg (dot3 K u kr) := by
  have ex : K.add kq.x kr.x = K.neg kp.x := congrArg V3.x ht
  have ey : K.add kq.y kr.y = K.neg kp.y := congrArg V3.y ht
  have ez : K.add kq.z kr.z = K.neg kp.z := congrArg V3.z ht
  have hd' : K.add (K.add (K.mul u.x kp.x) (K.mul u.y kp.y)) (K.mul u.z kp.z) = K.zero := hd
  show K.add (K.add (K.mul u.x kq.x) (K.mul u.y kq.y)) (K.mul u.z kq.z)
    = K.neg (K.add (K.add (K.mul u.x kr.x) (K.mul u.y kr.y)) (K.mul u.z kr.z))
  calc _ = K.add (K.add (K.add (K.mul u.x (K.add kq.x kr.x)) (K.mul u.y (K.add kq.y kr.y))) (K.mul u.z (K.add kq.z kr.z)))
          (K.neg (K.add (K.add (K.mul u.x kr.x) (K.mul u.y kr.y)) (K.mul u.z kr.z))) := by lib_ring
    _ = K.add (K.neg (K.add (K.add (K.mul u.x kp.x) (K.mul u.y kp.y)) (K.mul u.z kp.z)))
          (K.neg (K.add (K.add (K.mul u.x kr.x) (K.mul u.y kr.y)) (K.mul u.z kr.z))) := by
        rw [ex, ey, ez]; lib_ring
    _ = _ := by rw [hd']; lib_ring

theorem coef_div (δ : I → I → I → R) (ι : R) (k u : I → V3 R) (p q r : I)
    (htri : δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hdiv : dot3 K (u p) (k p) = K.zero) :
    coef K δ ι k u p q r = K.neg (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k r)))) := by
  unfold coef
  cases htri with
  | inl h0 => rw [h0]; lib_ring
  | inr h1 =>
    rw [dot_triad K (u p) (k p) (k q) (k r) h1.2 hdiv]
    lib_ring

end Gen
end NlDivForm

#print axioms NlDivForm.dot_triad
#print axioms NlDivForm.coef_div
