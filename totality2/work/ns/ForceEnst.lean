/-
  ns/ForceEnst.lean — T37 cycle 936 (goal G624): the enstrophy form of the Galerkin force bound, over any commutative
  ring with a nonnegative cone (ℚ included). Grouping Cauchy–Schwarz differently from ForceBound.force_mode:
    |N_r(u, v)|² ≤ ι² · (Σ_p Σ_q δ(p,q,r)²) · Σ_p Σ_q |u_p|² |k_q|² |v_q|²
                 = ι² · T_r · E(u) · Z(v)      (T_r = Σ_p Σ_q δ², Z(v) = Σ_q |k_q|²|v_q|²)
  — the discrete form of |(u·∇)v| ≲ |u| |∇v|: the truncation enters only through the triad count T_r, which is at
  most the number of modes p (for each p, r at most one q closes the triad k_q = −k_p − k_r).

  Lean 4 core plus ns/ForceBound (double_cs, dot3_cs, lsum_le, dot3_nn, sum3_split), ns/GalerkinForce (Nl, coef).
-/
import ns.ForceBound

namespace ForceEnst
open DetChain NSChain LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem force_enst (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (r : I) :
    Le K P (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => lsum K (fun q => K.mul (δ p q r) (δ p q r)) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (dot3 K (u p) (u p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l))) := by
  -- component c: N_{r,c} = Σ Σ (δ ι) · ((u_p·k_q) v_{q,c})
  have comp : ∀ (vc : I → R), Le K P
      (K.mul (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (vc q)) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (vc q)) l) l))
      (K.mul (lsum K (fun p => lsum K (fun q => K.mul (K.mul ι (δ p q r)) (K.mul ι (δ p q r))) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (K.mul (dot3 K (u p) (k q)) (vc q)) (K.mul (dot3 K (u p) (k q)) (vc q))) l) l)) := by
    intro vc
    have cs := double_cs K P (fun p q => K.mul ι (δ p q r)) (fun p q => K.mul (dot3 K (u p) (k q)) (vc q)) l
    have e : ∀ p q, K.mul (coef K δ ι k u p q r) (vc q) = K.mul (K.mul ι (δ p q r)) (K.mul (dot3 K (u p) (k q)) (vc q)) := by
      intro p q; unfold coef; lib_ring
    rw [lsum_ext K _ _ (fun p => lsum_ext K _ _ (fun q => e p q) l) l]
    exact cs
  have s := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ (comp (fun q => (v q).x)) (comp (fun q => (v q).y))) (comp (fun q => (v q).z))
  generalize hD : lsum K (fun p => lsum K (fun q => K.mul (K.mul ι (δ p q r)) (K.mul ι (δ p q r))) l) l = Dl at s
  have hDn : P.nn Dl := by rw [← hD]; exact lsum_nn K P _ (fun p => lsum_nn K P _ (fun q => P.nn_sq _) l) l
  -- regroup: Σ_c Dl·ΣΣ (w v_c)² = Dl · ΣΣ w² |v_q|²   (w = u_p·k_q)
  have e1 : ∀ (A : R), K.add (K.add (K.mul A (lsum K (fun p => lsum K (fun q => K.mul (K.mul (dot3 K (u p) (k q)) (v q).x) (K.mul (dot3 K (u p) (k q)) (v q).x)) l) l))
        (K.mul A (lsum K (fun p => lsum K (fun q => K.mul (K.mul (dot3 K (u p) (k q)) (v q).y) (K.mul (dot3 K (u p) (k q)) (v q).y)) l) l)))
        (K.mul A (lsum K (fun p => lsum K (fun q => K.mul (K.mul (dot3 K (u p) (k q)) (v q).z) (K.mul (dot3 K (u p) (k q)) (v q).z)) l) l))
      = K.mul A (lsum K (fun p => lsum K (fun q => K.mul (K.mul (dot3 K (u p) (k q)) (dot3 K (u p) (k q))) (dot3 K (v q) (v q))) l) l) := by
    intro A
    rw [← K.distrib, ← K.distrib, ← lsum_add, ← lsum_add]
    congr 1
    apply lsum_ext; intro p
    rw [← lsum_add, ← lsum_add]
    apply lsum_ext; intro q
    show _ = K.mul (K.mul (dot3 K (u p) (k q)) (dot3 K (u p) (k q))) (K.add (K.add (K.mul (v q).x (v q).x) (K.mul (v q).y (v q).y)) (K.mul (v q).z (v q).z))
    generalize dot3 K (u p) (k q) = w
    lib_ring
  rw [e1] at s
  have b := lsum_le K P _ _ (fun p => lsum_le K P _ _ (fun q =>
      le_mul_nn K P (dot3 K (v q) (v q)) _ _ (dot3_nn K P (v q)) (dot3_cs K P (u p) (k q))) l) l
  have b2 := le_mul_nn K P _ _ _ hDn b
  have hDl : Dl = K.mul (K.mul ι ι) (lsum K (fun p => lsum K (fun q => K.mul (δ p q r) (δ p q r)) l) l) := by
    rw [← hD, ← lsum_mul_left]
    apply lsum_ext; intro p
    rw [← lsum_mul_left]
    apply lsum_ext; intro q; lib_ring
  have b3 : Le K P (K.mul Dl (lsum K (fun p => lsum K (fun q => K.mul (K.mul (dot3 K (u p) (k q)) (dot3 K (u p) (k q))) (dot3 K (v q) (v q))) l) l))
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => lsum K (fun q => K.mul (δ p q r) (δ p q r)) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (dot3 K (u p) (u p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l))) := by
    have e2 : lsum K (fun p => lsum K (fun q => K.mul (dot3 K (v q) (v q)) (K.mul (dot3 K (u p) (k q)) (dot3 K (u p) (k q)))) l) l
        = lsum K (fun p => lsum K (fun q => K.mul (K.mul (dot3 K (u p) (k q)) (dot3 K (u p) (k q))) (dot3 K (v q) (v q))) l) l :=
      lsum_ext K _ _ (fun p => lsum_ext K _ _ (fun q => K.mul_comm _ _) l) l
    have e3 : lsum K (fun p => lsum K (fun q => K.mul (dot3 K (v q) (v q)) (K.mul (dot3 K (u p) (u p)) (dot3 K (k q) (k q)))) l) l
        = lsum K (fun p => lsum K (fun q => K.mul (dot3 K (u p) (u p)) (K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q)))) l) l :=
      lsum_ext K _ _ (fun p => lsum_ext K _ _ (fun q => by lib_ring) l) l
    rw [e2, e3, hDl] at b2
    cases b2 with
    | intro w hw => exact ⟨w, hw.1, by rw [hDl]; exact hw.2.trans (by lib_ring)⟩
  exact le_trans' K P _ _ _ s b3

end Gen

end ForceEnst

#print axioms ForceEnst.force_enst
