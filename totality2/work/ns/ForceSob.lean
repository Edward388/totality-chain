/-
  ns/ForceSob.lean — T37 cycle 939 (goal G624b): a truncation-uniform form of the Galerkin force bound, over any
  commutative ring with a nonnegative cone (ℚ included). Weights μ_p ν_p = 1, a triad indicator δ ∈ {0, 1} with the
  triad sparsity of Fourier modes (for fixed p and r at most one q, for fixed p and q at most one r):
    spA : Σ_{q∈l} δ(p,q,r) ≤ 1,     spB : Σ_{r∈l} δ(p,q,r) ≤ 1.
  Then, with H_μ(u) = Σ_p μ_p²|u_p|², Z(v) = Σ_q |k_q|²|v_q|²,
    mode_sob    |N_r(u,v)|² ≤ ι² · Σ_pΣ_q δ μ_p²|u_p|² · Σ_pΣ_q δ ν_p²|k_q|²|v_q|²
    total_sob   Σ_r |N_r(u,v)|² ≤ ι² · H_μ(u) · (Σ_p ν_p²) · Z(v)
  — the discrete ‖(u·∇)v‖² ≤ ‖u‖²_{L∞}‖∇v‖² with ‖u‖²_{L∞} ≤ H_μ(u)·Σ_p ν_p²; with μ_p² = |k_p|^{2s} the factor
  Σ_p ν_p² = Σ_p |k_p|^{−2s} is bounded uniformly in the truncation for s > 3/2.

  Lean 4 core plus ns/VecCS (vec_double_cs), ns/ForceBound (lsum_le, lsum_nn, dot3_nn), ns/GalerkinForce (Nl, coef).
-/
import ns.VecCS

namespace ForceSob
open DetChain NSChain LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound VecCS LerayProj

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem le_mul_right' {x y z : R} (h : Le K P x y) (hz : P.nn z) : Le K P (K.mul x z) (K.mul y z) := by
  cases h with
  | intro d hd => exact ⟨K.mul d z, P.nn_mul _ _ hd.1 hz, by rw [← hd.2]; lib_ring⟩

def sm (c : R) (v : V3 R) : V3 R := ⟨K.mul c v.x, K.mul c v.y, K.mul c v.z⟩

theorem dot_sm (c d : R) (a b : V3 R) : dot3 K (sm K c a) (sm K d b) = K.mul (K.mul c d) (dot3 K a b) := by
  show K.add (K.add (K.mul (K.mul c a.x) (K.mul d b.x)) (K.mul (K.mul c a.y) (K.mul d b.y))) (K.mul (K.mul c a.z) (K.mul d b.z))
    = K.mul (K.mul c d) (K.add (K.add (K.mul a.x b.x) (K.mul a.y b.y)) (K.mul a.z b.z))
  lib_ring

/-- One component of the force as a double sum of dot products. -/
theorem comp_eq (l : List I) (δ : I → I → I → R) (ι : R) (k u : I → V3 R) (μ ν : I → R) (vc : I → R) (r : I)
    (hδ : ∀ p q, K.mul (δ p q r) (δ p q r) = δ p q r) (hμν : ∀ p, K.mul (μ p) (ν p) = K.one) :
    lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (vc q)) l) l
      = lsum K (fun p => lsum K (fun q => dot3 K (sm K (K.mul (K.mul (δ p q r) ι) (μ p)) (u p))
          (sm K (K.mul (K.mul (δ p q r) (ν p)) (vc q)) (k q))) l) l := by
  apply lsum_ext; intro p; apply lsum_ext; intro q
  rw [dot_sm]
  unfold coef
  have e : K.mul (K.mul (K.mul (δ p q r) ι) (μ p)) (K.mul (K.mul (δ p q r) (ν p)) (vc q))
      = K.mul (K.mul (K.mul (δ p q r) (δ p q r)) ι) (K.mul (K.mul (μ p) (ν p)) (vc q)) := by lib_ring
  rw [e, hδ, hμν]
  generalize dot3 K (u p) (k q) = w
  lib_ring

theorem mode_sob (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (μ ν : I → R) (r : I)
    (hδ : ∀ p q, K.mul (δ p q r) (δ p q r) = δ p q r) (hμν : ∀ p, K.mul (μ p) (ν p) = K.one) :
    Le K P (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))
      (K.mul (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (K.mul (δ p q r) ι) (μ p)) (K.mul (K.mul (δ p q r) ι) (μ p)))
          (dot3 K (u p) (u p))) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
          (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l)) := by
  have cs : ∀ vc : I → R, Le K P
      (K.mul (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (vc q)) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (vc q)) l) l))
      (K.mul (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (K.mul (δ p q r) ι) (μ p)) (K.mul (K.mul (δ p q r) ι) (μ p)))
          (dot3 K (u p) (u p))) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (K.mul (δ p q r) (ν p)) (vc q)) (K.mul (K.mul (δ p q r) (ν p)) (vc q)))
          (dot3 K (k q) (k q))) l) l)) := by
    intro vc
    rw [comp_eq K l δ ι k u μ ν vc r hδ hμν]
    have c := vec_double_cs K P (fun p q => sm K (K.mul (K.mul (δ p q r) ι) (μ p)) (u p))
      (fun p q => sm K (K.mul (K.mul (δ p q r) (ν p)) (vc q)) (k q)) l
    rw [lsum_ext K _ _ (fun p => lsum_ext K _ _ (fun q => dot_sm K _ _ (u p) (u p)) l) l,
      lsum_ext K _ _ (fun p => lsum_ext K _ _ (fun q => dot_sm K _ _ (k q) (k q)) l) l] at c
    exact c
  have s := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ (cs (fun q => (v q).x)) (cs (fun q => (v q).y))) (cs (fun q => (v q).z))
  refine le_trans' K P _ _ _ s ⟨K.zero, P.nn_zero, ?_⟩
  rw [add_zero', ← K.distrib, ← K.distrib, ← lsum_add, ← lsum_add]
  congr 1
  apply lsum_ext; intro p
  rw [← lsum_add, ← lsum_add]
  apply lsum_ext; intro q
  show _ = K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
    (K.mul (dot3 K (k q) (k q)) (K.add (K.add (K.mul (v q).x (v q).x) (K.mul (v q).y (v q).y)) (K.mul (v q).z (v q).z)))
  generalize dot3 K (k q) (k q) = kk
  generalize K.mul (δ p q r) (ν p) = dn
  lib_ring

theorem total_sob (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (μ ν : I → R)
    (h01 : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one) (hμν : ∀ p, K.mul (μ p) (ν p) = K.one)
    (spA : ∀ p r, Le K P (lsum K (fun q => δ p q r) l) K.one) (spB : ∀ p q, Le K P (lsum K (fun r => δ p q r) l) K.one) :
    Le K P (lsum K (fun r => dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r)) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) l)
        (K.mul (lsum K (fun p => K.mul (ν p) (ν p)) l) (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))) l)))) := by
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
  -- B_r ≥ 0 and Σ_r B_r ≤ (Σν²) Z
  have hBn : ∀ r, P.nn (lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
      (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l) := fun r =>
    lsum_nn K P _ (fun p => lsum_nn K P _ (fun q => P.nn_mul _ _ (P.nn_sq _) (P.nn_mul _ _ (dot3_nn K P _) (dot3_nn K P _))) l) l
  have s1 := lsum_le K P _ _ (fun r => le_trans' K P _ _ _ (mode_sob K P l δ ι k u v μ ν r (fun p q => hδ p q r) hμν)
    (le_mul_right' K P (hA r) (hBn r))) l
  refine le_trans' K P _ _ _ s1 ?_
  rw [lsum_mul_left]
  have Hn : P.nn H := by rw [← hH]; exact lsum_nn K P _ (fun p => P.nn_mul _ _ (P.nn_sq _) (dot3_nn K P _)) l
  have key : Le K P (lsum K (fun r => lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
      (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l) l)
      (K.mul (lsum K (fun p => K.mul (ν p) (ν p)) l) (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))) l)) := by
    -- Σ_r Σ_p Σ_q (δν)² W_q = Σ_p Σ_q ν_p² W_q Σ_r δ ≤ Σ_p Σ_q ν_p² W_q
    have sw : lsum K (fun r => lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l) l
        = lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))))
            (lsum K (fun r => δ p q r) l)) l) l := by
      rw [lsum_swap K (fun r p => lsum K (fun q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l l]
      apply lsum_ext; intro p
      rw [lsum_swap K (fun r q => K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p)))
        (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l l]
      apply lsum_ext; intro q
      rw [← lsum_mul_left]
      apply lsum_ext; intro r
      have t : K.mul (K.mul (K.mul (δ p q r) (ν p)) (K.mul (δ p q r) (ν p))) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))
          = K.mul (K.mul (δ p q r) (δ p q r)) (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) := by lib_ring
      rw [t, hδ]; lib_ring
    rw [sw]
    refine le_trans' K P _ _ _ (lsum_le K P _ _ (fun p => lsum_le K P _
      (fun q => K.mul (K.mul (K.mul (ν p) (ν p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) K.one)
      (fun q => le_mul_nn K P _ _ _ (P.nn_mul _ _ (P.nn_sq _) (P.nn_mul _ _ (dot3_nn K P _) (dot3_nn K P _))) (spB p q)) l) l)
      ⟨K.zero, P.nn_zero, ?_⟩
    rw [add_zero']
    have e2 := double_factor K l K.one (fun p => K.mul (ν p) (ν p)) (fun q => K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))
    rw [K.one_mul] at e2
    rw [← e2]
    apply lsum_ext; intro p; apply lsum_ext; intro q; lib_ring

  have m := le_mul_nn K P (K.mul (K.mul ι ι) H) _ _ (P.nn_mul _ _ (P.nn_sq ι) Hn) key
  refine le_trans' K P _ _ _ m ⟨K.zero, P.nn_zero, ?_⟩
  rw [add_zero']
  generalize lsum K (fun p => K.mul (ν p) (ν p)) l = Nu
  generalize lsum K (fun q => K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))) l = Z
  lib_ring
end Gen

end ForceSob

#print axioms ForceSob.dot_sm
#print axioms ForceSob.comp_eq
#print axioms ForceSob.mode_sob
#print axioms ForceSob.total_sob
