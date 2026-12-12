/-
  ns/RiccatiGen.lean — T37 cycle 179: the discrete Riccati comparison for any monotone growth, and the cubic case.

  Lean 4 core plus ns/Riccati (rep, le_add, le_mul_left, le_sq, rep_mono, le_ex), NSChain, lib/RingTac.
    riccati_gen   z_{k+1} ≤ z_k + δ g(z_k), g(x) ≤ G on [0, 2B], z_0 ≤ B, N·δG ≤ B  ⇒  z_k ≤ 2B (k ≤ N)
    cube_mono     0 ≤ x ≤ y  ⇒  x³ ≤ y³
    riccati3      z_{k+1} ≤ z_k + δ z_k³, N·δ(2B)³ ≤ B  ⇒  z_k ≤ 2B (k ≤ N)
  With Young34 (z' ≤ z + h(κ⁴/4ν³)z³): the 3D local existence time from the measured stretching bound,
  N h ≤ ν³/(2κ⁴Z_0²) (δ = hκ⁴/(4ν³), B = Z_0), uniform in the truncation.
-/
import ns.Riccati

namespace RiccatiGen
open DetChain NSChain LibRing Riccati

variable {R : Type} (K : CRing R)

theorem riccati_gen_inv (P : Cone K) (z : Nat → R) (g : R → R) (B G δ : R) (N : Nat)
    (hz : ∀ k, P.nn (z k)) (hδ : P.nn δ) (hG : P.nn G)
    (hg : ∀ x, P.nn x → Le K P x (K.add B B) → Le K P (g x) G)
    (step : ∀ k, Le K P (z (k + 1)) (K.add (z k) (K.mul δ (g (z k)))))
    (h0 : Le K P (z 0) B) (hN : Le K P (rep K (K.mul δ G) N) B) :
    ∀ k, k ≤ N → Le K P (z k) (K.add B (rep K (K.mul δ G) k))
  | 0, _ => by
    show Le K P (z 0) (K.add B K.zero)
    rw [add_zero']; exact h0
  | k + 1, hk => by
    have q_nn : P.nn (K.mul δ G) := P.nn_mul _ _ hδ hG
    have ih := riccati_gen_inv P z g B G δ N hz hδ hG hg step h0 hN k (Nat.le_of_succ_le hk)
    cases le_ex (Nat.le_of_succ_le hk) with
    | intro j hj =>
    have r : Le K P (rep K (K.mul δ G) k) B := by
      have m := rep_mono K P _ q_nn k j
      rw [← hj] at m
      exact le_trans' K P _ _ _ m hN
    have z2 : Le K P (z k) (K.add B B) := le_trans' K P _ _ _ ih (le_add K P _ _ _ _ (le_refl' K P B) r)
    have gg := Riccati.le_mul_left K P δ _ _ hδ (hg (z k) (hz k) z2)
    refine le_trans' K P _ _ _ (step k) ?_
    have e : K.add B (rep K (K.mul δ G) (k + 1)) = K.add (K.add B (rep K (K.mul δ G) k)) (K.mul δ G) := by
      show K.add B (K.add _ _) = _; rw [K.add_assoc]
    rw [e]
    exact le_add K P _ _ _ _ ih gg

/-- **Discrete local existence for any monotone growth.** -/
theorem riccati_gen (P : Cone K) (z : Nat → R) (g : R → R) (B G δ : R) (N : Nat)
    (hz : ∀ k, P.nn (z k)) (hδ : P.nn δ) (hG : P.nn G)
    (hg : ∀ x, P.nn x → Le K P x (K.add B B) → Le K P (g x) G)
    (step : ∀ k, Le K P (z (k + 1)) (K.add (z k) (K.mul δ (g (z k)))))
    (h0 : Le K P (z 0) B) (hN : Le K P (rep K (K.mul δ G) N) B)
    (k : Nat) (hk : k ≤ N) : Le K P (z k) (K.add B B) := by
  cases le_ex hk with
  | intro j hj =>
  have m := rep_mono K P _ (P.nn_mul _ _ hδ hG) k j
  rw [← hj] at m
  exact le_trans' K P _ _ _ (riccati_gen_inv K P z g B G δ N hz hδ hG hg step h0 hN k hk)
    (le_add K P _ _ _ _ (le_refl' K P B) (le_trans' K P _ _ _ m hN))

theorem cube_mono (P : Cone K) (x y : R) (hx : P.nn x) (h : Le K P x y) :
    Le K P (K.mul x (K.mul x x)) (K.mul y (K.mul y y)) := by
  cases h with
  | intro d h =>
    -- y³ − x³ = d(3x² + 3xd + d²) with x, d ≥ 0
    refine ⟨K.add (K.add (K.mul d (K.add (K.add (K.mul x x) (K.mul x x)) (K.mul x x)))
        (K.mul (K.mul d d) (K.add (K.add x x) x))) (K.mul d (K.mul d d)), ?_, ?_⟩
    · have hd := h.1
      have hxx := P.nn_sq x
      exact P.nn_add _ _ (P.nn_add _ _ (P.nn_mul _ _ hd (P.nn_add _ _ (P.nn_add _ _ hxx hxx) hxx))
        (P.nn_mul _ _ (P.nn_sq d) (P.nn_add _ _ (P.nn_add _ _ hx hx) hx))) (P.nn_mul _ _ hd (P.nn_sq d))
    · rw [← h.2]; lib_ring

/-- **Cubic Riccati (3D enstrophy with the stretching bound).** -/
theorem riccati3 (P : Cone K) (z : Nat → R) (B δ : R) (N : Nat)
    (hz : ∀ k, P.nn (z k)) (hδ : P.nn δ) (hB : P.nn B)
    (step : ∀ k, Le K P (z (k + 1)) (K.add (z k) (K.mul δ (K.mul (z k) (K.mul (z k) (z k))))))
    (h0 : Le K P (z 0) B)
    (hN : Le K P (rep K (K.mul δ (K.mul (K.add B B) (K.mul (K.add B B) (K.add B B)))) N) B)
    (k : Nat) (hk : k ≤ N) : Le K P (z k) (K.add B B) :=
  riccati_gen K P z (fun x => K.mul x (K.mul x x)) B _ δ N hz hδ
    (P.nn_mul _ _ (P.nn_add _ _ hB hB) (P.nn_sq _))
    (fun x hx hxB => cube_mono K P x _ hx hxB) step h0 hN k hk

end RiccatiGen

#print axioms RiccatiGen.riccati_gen_inv
#print axioms RiccatiGen.riccati_gen
#print axioms RiccatiGen.cube_mono
#print axioms RiccatiGen.riccati3
