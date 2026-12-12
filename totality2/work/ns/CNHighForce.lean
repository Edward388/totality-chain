/-
  ns/CNHighForce.lean — T37 G795-P, lemma P5b-b: the CN high-shell bound with the actual Galerkin force. For the
  projected CN step a' − a = h(−νw(a' + a) + P_r N_r(s, s)), weights V_r = χ_r ν_r with χ_r ∈ {0, 1} and χ_r = 1 only
  on damped modes (hνw_r ≥ 1), and any bound 2G ≤ B for G = Σ_r ν_r|N_r(s, s)|² (ForceHm1.hm1 gives one):
      2 Σ_r χ_r ν_r q_r²|a'_r|² ≤ 2·2 Σ_r χ_r ν_r q_r²|a_r|² + 2h²·B          (hi_force)
  (CNHighShell.hi_sum, the Leray projection is a contraction LerayProj3.proj_le, χ ≤ 1). With ν_r w_r = 1 the
  weight ν_r q_r² is h²ν² w_r: the high-shell enstrophy after a step is at most twice the old one plus
  (2/ν²)·(H⁻¹ norm of the force).

  Lean 4 core plus ns/CNHighShell, ns/LerayProj3, ns/ForceHm1. Proofs by hand.
-/
import ns.CNHighShell
import ns.LerayProj3
import ns.ForceHm1

namespace CNHighForce
open DetChain NSChain LibRing FourierGalerkin GalerkinForce LerayProj PlanarCN CNYoung TriadSum

variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

/-- **High shells after one CN step, with the Galerkin force.** -/
theorem hi_force (h ν ι : R) (l : List I) (δ : I → I → I → R) (k s a' a : I → V3 R) (κ w νr χ : I → R)
    (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (proj K (κ r) (k r) (Nl K l δ ι k s s r)))
    (hκn : ∀ r, P.nn (κ r)) (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (hνn : ∀ r, P.nn (νr r))
    (hχ : ∀ r, χ r = K.zero ∨ (χ r = K.one ∧ Le K P K.one (K.mul h (K.mul ν (w r)))))
    (Bnd : R) (hG : Le K P (K.add (lsum K (fun r => K.mul (νr r) (dot3 K (Nl K l δ ι k s s r) (Nl K l δ ι k s s r))) l)
        (lsum K (fun r => K.mul (νr r) (dot3 K (Nl K l δ ι k s s r) (Nl K l δ ι k s s r))) l)) Bnd) :
    Le K P (K.add (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a' r) (a' r)))) l)
        (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a' r) (a' r)))) l))
      (K.add (K.add (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a r) (a r)))) l))
          (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a r) (a r)))) l)))
        (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) Bnd)) := by
  have o := one_nn K P
  have hV : ∀ r, P.nn (K.mul (χ r) (νr r)) := fun r => by
    cases hχ r with
    | inl h0 => rw [h0, zero_mul']; exact P.nn_zero
    | inr h1 => rw [h1.1, K.one_mul]; exact hνn r
  have hq : ∀ r, K.mul (χ r) (νr r) = K.zero ∨ Le K P K.one (K.mul h (K.mul ν (w r))) := fun r => by
    cases hχ r with
    | inl h0 => exact Or.inl (by rw [h0, zero_mul'])
    | inr h1 => exact Or.inr h1.2
  have hs : Le K P (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a' r) (a' r)))) l)
      (K.add (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a r) (a r)))) l))
        (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (lsum K (fun r => K.mul (K.mul (χ r) (νr r))
          (dot3 K (proj K (κ r) (k r) (Nl K l δ ι k s s r)) (proj K (κ r) (k r) (Nl K l δ ι k s s r)))) l))) :=
    CNHighShell.hi_sum K P h ν w (fun r => K.mul (χ r) (νr r)) a' a (fun r => proj K (κ r) (k r) (Nl K l δ ι k s s r)) st hV hq l
  have hF : Le K P (lsum K (fun r => K.mul (K.mul (χ r) (νr r))
        (dot3 K (proj K (κ r) (k r) (Nl K l δ ι k s s r)) (proj K (κ r) (k r) (Nl K l δ ι k s s r)))) l)
      (lsum K (fun r => K.mul (νr r) (dot3 K (Nl K l δ ι k s s r) (Nl K l δ ι k s s r))) l) := by
    refine lsum_le2 K P _ _ (fun r => ?_) l
    cases hχ r with
    | inl h0 =>
      rw [h0, zero_mul', zero_mul']
      exact ⟨_, P.nn_mul _ _ (hνn r) (d3nn K P _), K.zero_add _⟩
    | inr h1 =>
      rw [h1.1, K.one_mul]
      exact le_mul_nn' K P (νr r) _ _ (hνn r) (LerayProj3.proj_le K P (κ r) (k r) (Nl K l δ ι k s s r) (hκn r) (hκ r))
  have h2n : P.nn (K.mul (K.add K.one K.one) (K.mul h h)) := P.nn_mul _ _ (P.nn_add _ _ o o) (P.nn_sq h)
  have s3 := le_trans' K P _ _ _ hs (Riccati.le_add K P _ _ _ _ (le_refl' K P _) (le_mul_nn' K P _ _ _ h2n hF))
  have s4 := Riccati.le_add K P _ _ _ _ s3 s3
  refine le_trans' K P _ _ _ s4 (le_trans' K P _ _ _ ⟨K.zero, P.nn_zero, ?_⟩
    (Riccati.le_add K P _ _ _ _ (le_refl' K P _) (le_mul_nn' K P _ _ _ h2n hG)))
  rw [add_zero']
  generalize lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a r) (a r)))) l = A
  generalize lsum K (fun r => K.mul (νr r) (dot3 K (Nl K l δ ι k s s r) (Nl K l δ ι k s s r))) l = G
  lib_ring

end CNHighForce

#print axioms CNHighForce.hi_force
