/-
  ns/ForceSobW.lean — T37 cycle 1061 (goal G656b, piece ii): the Galerkin force bound with an output weight W_r, over
  a commutative ring with a nonnegative cone. If the weight satisfies the triad triangle inequality
  δ(p,q,r)·W_r ≤ δ(p,q,r)·(2W_p + 2W_q) (for W = |k|² and k_r = −(k_p + k_q)), then
    total_sobW   Σ_r W_r|N_r(u,v)|² ≤ ι²·H_μ(u)·Σ_pΣ_q ν_p²(2W_p + 2W_q)|k_q|²|v_q|²,
  the derivative of the force distributed onto the inputs — the H²-level counterpart of ForceSob.total_sob.
    total_sobWc  the same with δ·W_r ≤ δ·c(W_p + W_q) for a constant c ≥ 0 (for W = |k|⁴, c = 8).

  Lean 4 core plus ns/ForceSob (mode_sob, le_mul_right'), ns/FourierGalerkin (lsum_swap).
-/
import ns.ForceSob

namespace ForceSobW
open DetChain NSChain LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound VecCS LerayProj ForceSob

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem total_sobW (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (μ ν W : I → R) (hW : ∀ r, P.nn (W r))
    (htri : ∀ p q r, Le K P (K.mul (δ p q r) (W r)) (K.mul (δ p q r) (K.add (K.add (W p) (W p)) (K.add (W q) (W q)))))
    (h01 : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one) (hμν : ∀ p, K.mul (μ p) (ν p) = K.one)
    (spA : ∀ p r, Le K P (lsum K (fun q => δ p q r) l) K.one) (spB : ∀ p q, Le K P (lsum K (fun r => δ p q r) l) K.one) :
    Le K P (lsum K (fun r => K.mul (W r) (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) l)
        (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.add (K.add (W p) (W p)) (K.add (W q) (W q))))
          (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l))) := by
  have hδ : ∀ p q r, K.mul (δ p q r) (δ p q r) = δ p q r := by
    intro p q r
    cases h01 p q r with
    | inl h => rw [h]; exact zero_mul' K _
    | inr h => rw [h]; exact K.one_mul _
  have hδn : ∀ p q r, P.nn (δ p q r) := by
    intro p q r; rw [← hδ]; exact P.nn_sq _
  generalize hH : lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) l = H
  -- A_r ≤ ι² H
  have hA : ∀ r, Le K P (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (K.mul (δ p q r) ι) (μ p)) (K.mul (K.mul (δ p q r) ι) (μ p)))
      (dot3 K (u p) (u p))) l) l) (K.mul (K.mul ι ι) H) := by
    intro r
    have e : lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (K.mul (δ p q r) ι) (μ p)) (K.mul (K.mul (δ p q r) ι) (μ p)))
        (dot3 K (u p) (u p))) l) l
        = K.mul (K.mul ι ι) (lsum K (fun p => K.mul (K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) (lsum K (fun q => δ p q r) l)) l) := by
      rw [← lsum_mul_left]
      apply lsum_ext; intro p
      rw [← lsum_mul_left, ← lsum_mul_left]
      apply lsum_ext; intro q
      have t : K.mul (K.mul (K.mul (K.mul (δ p q r) ι) (μ p)) (K.mul (K.mul (δ p q r) ι) (μ p))) (dot3 K (u p) (u p))
          = K.mul (K.mul (δ p q r) (δ p q r)) (K.mul (K.mul ι ι) (K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p)))) := by lib_ring
      rw [t, hδ]; lib_ring
    rw [e, ← hH]
    apply le_mul_nn K P _ _ _ (P.nn_sq ι)
    refine le_trans' K P _ _ _ (lsum_le K P _ (fun p => K.mul (K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) K.one)
      (fun p => le_mul_nn K P _ _ _ (P.nn_mul _ _ (P.nn_sq _) (dot3_nn K P _)) (spA p r)) l) ⟨K.zero, P.nn_zero, ?_⟩
    rw [add_zero']; apply lsum_ext; intro p; exact mul_one' K _
  have hBn : ∀ r, P.nn (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
      (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l) := fun r =>
    lsum_nn K P _ (fun p => lsum_nn K P _ (fun q => P.nn_mul _ _ (P.nn_sq _) (P.nn_mul _ _ (dot3_nn K P _) (dot3_nn K P _))) l) l
  have s1 := lsum_le K P _ _ (fun r => le_mul_nn K P (W r) _ _ (hW r)
    (le_trans' K P _ _ _ (mode_sob K P l δ ι k u v μ ν r (fun p q => hδ p q r) hμν) (le_mul_right' K P (hA r) (hBn r)))) l
  refine le_trans' K P _ _ _ s1 ?_
  have Hn : P.nn H := by rw [← hH]; exact lsum_nn K P _ (fun p => P.nn_mul _ _ (P.nn_sq _) (dot3_nn K P _)) l
  have e0 : lsum K (fun r => K.mul (W r) (K.mul (K.mul (K.mul ι ι) H)
      (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l))) l
      = K.mul (K.mul (K.mul ι ι) H) (lsum K (fun r => K.mul (W r)
      (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l)) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  rw [e0]
  -- Σ_r W_r B_r = Σ_p Σ_q ν_p² X_q Σ_r δ W_r ≤ Σ_p Σ_q ν_p² X_q (2W_p + 2W_q) Σ_r δ ≤ ...
  have sw : lsum K (fun r => K.mul (W r) (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l)) l
      = lsum K (fun p => lsum K (fun q => lsum K (fun r => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          (K.mul (δ p q r) (W r))) l) l) l := by
    have e1 : lsum K (fun r => K.mul (W r) (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l)) l
        = lsum K (fun r => lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          (K.mul (δ p q r) (W r))) l) l) l := by
      apply lsum_ext; intro r
      rw [← lsum_mul_left]
      apply lsum_ext; intro p
      rw [← lsum_mul_left]
      apply lsum_ext; intro q
      have t : K.mul (W r) (K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p))) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          = K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) (K.mul (K.mul (δ p q r) (δ p q r)) (W r)) := by lib_ring
      rw [t, hδ]
    rw [e1, lsum_swap K (fun r p => lsum K (fun q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          (K.mul (δ p q r) (W r))) l) l l]
    apply lsum_ext; intro p
    exact lsum_swap K (fun r q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          (K.mul (δ p q r) (W r))) l l
  rw [sw]
  suffices key : Le K P (lsum K (fun p => lsum K (fun q => lsum K (fun r => K.mul (K.mul (K.mul (ν p) (ν p))
      (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) (K.mul (δ p q r) (W r))) l) l) l)
      (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.add (K.add (W p) (W p)) (K.add (W q) (W q))))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l) by
    have m := le_mul_nn K P (K.mul (K.mul ι ι) H) _ _ (P.nn_mul _ _ (P.nn_sq ι) Hn) key
    exact le_trans' K P _ _ _ m ⟨K.zero, P.nn_zero, by rw [add_zero']; lib_ring⟩
  refine lsum_le K P _ _ (fun p => lsum_le K P _ _ (fun q => ?_) l) l
  -- Σ_r X (δ W_r) ≤ Σ_r X δ (2W_p + 2W_q) = X (2W_p+2W_q) Σ_r δ ≤ X (2W_p + 2W_q)
  have hX : P.nn (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) :=
    P.nn_mul _ _ (P.nn_sq _) (P.nn_mul _ _ (dot3_nn K P _) (dot3_nn K P _))
  have hWpq : P.nn (K.add (K.add (W p) (W p)) (K.add (W q) (W q))) :=
    P.nn_add _ _ (P.nn_add _ _ (hW p) (hW p)) (P.nn_add _ _ (hW q) (hW q))
  have a1 := lsum_le K P _ _ (fun r => le_mul_nn K P _ _ _ hX (htri p q r)) l
  have e2 : lsum K (fun r => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
      (K.mul (δ p q r) (K.add (K.add (W p) (W p)) (K.add (W q) (W q))))) l
      = K.mul (K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          (K.add (K.add (W p) (W p)) (K.add (W q) (W q)))) (lsum K (fun r => δ p q r) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  rw [e2] at a1
  have a2 := le_mul_nn K P _ _ _ (P.nn_mul _ _ hX hWpq) (spB p q)
  refine le_trans' K P _ _ _ a1 (le_trans' K P _ _ _ a2 ⟨K.zero, P.nn_zero, ?_⟩)
  rw [add_zero']; lib_ring

theorem total_sobWc (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (μ ν W : I → R) (hW : ∀ r, P.nn (W r))
    (c : R) (hc : P.nn c) (htri : ∀ p q r, Le K P (K.mul (δ p q r) (W r)) (K.mul (δ p q r) (K.mul c (K.add (W p) (W q)))))
    (h01 : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one) (hμν : ∀ p, K.mul (μ p) (ν p) = K.one)
    (spA : ∀ p r, Le K P (lsum K (fun q => δ p q r) l) K.one) (spB : ∀ p q, Le K P (lsum K (fun r => δ p q r) l) K.one) :
    Le K P (lsum K (fun r => K.mul (W r) (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) l)
        (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul c (K.add (W p) (W q))))
          (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l))) := by
  have hδ : ∀ p q r, K.mul (δ p q r) (δ p q r) = δ p q r := by
    intro p q r
    cases h01 p q r with
    | inl h => rw [h]; exact zero_mul' K _
    | inr h => rw [h]; exact K.one_mul _
  have hδn : ∀ p q r, P.nn (δ p q r) := by
    intro p q r; rw [← hδ]; exact P.nn_sq _
  generalize hH : lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) l = H
  -- A_r ≤ ι² H
  have hA : ∀ r, Le K P (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (K.mul (δ p q r) ι) (μ p)) (K.mul (K.mul (δ p q r) ι) (μ p)))
      (dot3 K (u p) (u p))) l) l) (K.mul (K.mul ι ι) H) := by
    intro r
    have e : lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (K.mul (δ p q r) ι) (μ p)) (K.mul (K.mul (δ p q r) ι) (μ p)))
        (dot3 K (u p) (u p))) l) l
        = K.mul (K.mul ι ι) (lsum K (fun p => K.mul (K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) (lsum K (fun q => δ p q r) l)) l) := by
      rw [← lsum_mul_left]
      apply lsum_ext; intro p
      rw [← lsum_mul_left, ← lsum_mul_left]
      apply lsum_ext; intro q
      have t : K.mul (K.mul (K.mul (K.mul (δ p q r) ι) (μ p)) (K.mul (K.mul (δ p q r) ι) (μ p))) (dot3 K (u p) (u p))
          = K.mul (K.mul (δ p q r) (δ p q r)) (K.mul (K.mul ι ι) (K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p)))) := by lib_ring
      rw [t, hδ]; lib_ring
    rw [e, ← hH]
    apply le_mul_nn K P _ _ _ (P.nn_sq ι)
    refine le_trans' K P _ _ _ (lsum_le K P _ (fun p => K.mul (K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) K.one)
      (fun p => le_mul_nn K P _ _ _ (P.nn_mul _ _ (P.nn_sq _) (dot3_nn K P _)) (spA p r)) l) ⟨K.zero, P.nn_zero, ?_⟩
    rw [add_zero']; apply lsum_ext; intro p; exact mul_one' K _
  have hBn : ∀ r, P.nn (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
      (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l) := fun r =>
    lsum_nn K P _ (fun p => lsum_nn K P _ (fun q => P.nn_mul _ _ (P.nn_sq _) (P.nn_mul _ _ (dot3_nn K P _) (dot3_nn K P _))) l) l
  have s1 := lsum_le K P _ _ (fun r => le_mul_nn K P (W r) _ _ (hW r)
    (le_trans' K P _ _ _ (mode_sob K P l δ ι k u v μ ν r (fun p q => hδ p q r) hμν) (le_mul_right' K P (hA r) (hBn r)))) l
  refine le_trans' K P _ _ _ s1 ?_
  have Hn : P.nn H := by rw [← hH]; exact lsum_nn K P _ (fun p => P.nn_mul _ _ (P.nn_sq _) (dot3_nn K P _)) l
  have e0 : lsum K (fun r => K.mul (W r) (K.mul (K.mul (K.mul ι ι) H)
      (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l))) l
      = K.mul (K.mul (K.mul ι ι) H) (lsum K (fun r => K.mul (W r)
      (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l)) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  rw [e0]
  -- Σ_r W_r B_r = Σ_p Σ_q ν_p² X_q Σ_r δ W_r ≤ Σ_p Σ_q ν_p² X_q (2W_p + 2W_q) Σ_r δ ≤ ...
  have sw : lsum K (fun r => K.mul (W r) (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l)) l
      = lsum K (fun p => lsum K (fun q => lsum K (fun r => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          (K.mul (δ p q r) (W r))) l) l) l := by
    have e1 : lsum K (fun r => K.mul (W r) (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l)) l
        = lsum K (fun r => lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          (K.mul (δ p q r) (W r))) l) l) l := by
      apply lsum_ext; intro r
      rw [← lsum_mul_left]
      apply lsum_ext; intro p
      rw [← lsum_mul_left]
      apply lsum_ext; intro q
      have t : K.mul (W r) (K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p))) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          = K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) (K.mul (K.mul (δ p q r) (δ p q r)) (W r)) := by lib_ring
      rw [t, hδ]
    rw [e1, lsum_swap K (fun r p => lsum K (fun q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          (K.mul (δ p q r) (W r))) l) l l]
    apply lsum_ext; intro p
    exact lsum_swap K (fun r q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          (K.mul (δ p q r) (W r))) l l
  rw [sw]
  suffices key : Le K P (lsum K (fun p => lsum K (fun q => lsum K (fun r => K.mul (K.mul (K.mul (ν p) (ν p))
      (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) (K.mul (δ p q r) (W r))) l) l) l)
      (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul c (K.add (W p) (W q))))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l) by
    have m := le_mul_nn K P (K.mul (K.mul ι ι) H) _ _ (P.nn_mul _ _ (P.nn_sq ι) Hn) key
    exact le_trans' K P _ _ _ m ⟨K.zero, P.nn_zero, by rw [add_zero']; lib_ring⟩
  refine lsum_le K P _ _ (fun p => lsum_le K P _ _ (fun q => ?_) l) l
  -- Σ_r X (δ W_r) ≤ Σ_r X δ (2W_p + 2W_q) = X (2W_p+2W_q) Σ_r δ ≤ X (2W_p + 2W_q)
  have hX : P.nn (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) :=
    P.nn_mul _ _ (P.nn_sq _) (P.nn_mul _ _ (dot3_nn K P _) (dot3_nn K P _))
  have hWpq : P.nn (K.mul c (K.add (W p) (W q))) :=
    P.nn_mul _ _ hc (P.nn_add _ _ (hW p) (hW q))
  have a1 := lsum_le K P _ _ (fun r => le_mul_nn K P _ _ _ hX (htri p q r)) l
  have e2 : lsum K (fun r => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
      (K.mul (δ p q r) (K.mul c (K.add (W p) (W q))))) l
      = K.mul (K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
          (K.mul c (K.add (W p) (W q)))) (lsum K (fun r => δ p q r) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  rw [e2] at a1
  have a2 := le_mul_nn K P _ _ _ (P.nn_mul _ _ hX hWpq) (spB p q)
  refine le_trans' K P _ _ _ a1 (le_trans' K P _ _ _ a2 ⟨K.zero, P.nn_zero, ?_⟩)
  rw [add_zero']; lib_ring

end Gen

end ForceSobW

#print axioms ForceSobW.total_sobW
#print axioms ForceSobW.total_sobWc
