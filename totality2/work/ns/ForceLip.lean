/-
  ns/ForceLip.lean — T37 cycle 923 (goal G614b, piece 3): the projected Galerkin force is locally Lipschitz, over
  any commutative ring with a nonnegative cone (ℚ included). For two states a, b with d = a − b, on a mode list l:
    Nl_sub     N(a, a) − N(b, b) = N(d, a) + N(b, d)
    lip_mode   |P_r N_r(a, a) − P_r N_r(b, b)|²
                 ≤ 2ι² (Σ_q|k_q|²) [ (Σ_p|d_p|²)(Σ_pΣ_q|a_q|²) + (Σ_p|b_p|²)(Σ_pΣ_q|d_q|²) ]
  (Leray projection linear and contracting, ForceBilin.Nl_diff, ForceBound.force_mode, |X + Y|² ≤ 2|X|² + 2|Y|²).

  Lean 4 core plus ns/ForceBilin, ns/ForceBound, ns/LerayProj3 (proj_le), ns/StepStab3 (sub3).
-/
import ns.ForceBilin
import ns.ForceBound
import ns.LerayProj3
import ns.StepStab3

namespace ForceLip
open DetChain NSChain LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBilin ForceBound LerayProj LerayProj3 StepStab3

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem Nl_congr (l : List I) (δ : I → I → I → R) (ι : R) (k u u' v v' : I → V3 R) (r : I)
    (hu : ∀ p, u p = u' p) (hv : ∀ q, v q = v' q) : Nl K l δ ι k u v r = Nl K l δ ι k u' v' r := by
  have hc : ∀ p q, coef K δ ι k u p q r = coef K δ ι k u' p q r := by
    intro p q; unfold coef; rw [hu p]
  apply v3_ext
  · show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).x) l) l
      = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (v' q).x) l) l
    apply lsum_ext; intro p; apply lsum_ext; intro q; rw [hc, hv]
  · show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).y) l) l
      = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (v' q).y) l) l
    apply lsum_ext; intro p; apply lsum_ext; intro q; rw [hc, hv]
  · show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).z) l) l
      = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (v' q).z) l) l
    apply lsum_ext; intro p; apply lsum_ext; intro q; rw [hc, hv]

theorem add_sub3 (b a : V3 R) : add3 K b (sub3 K a b) = a := by
  apply v3_ext
  · show K.add b.x (K.add a.x (K.neg b.x)) = a.x
    lib_ring
  · show K.add b.y (K.add a.y (K.neg b.y)) = a.y
    lib_ring
  · show K.add b.z (K.add a.z (K.neg b.z)) = a.z
    lib_ring

theorem Nl_sub (l : List I) (δ : I → I → I → R) (ι : R) (k a b : I → V3 R) (r : I) :
    sub3 K (Nl K l δ ι k a a r) (Nl K l δ ι k b b r)
      = add3 K (Nl K l δ ι k (fun p => sub3 K (a p) (b p)) a r) (Nl K l δ ι k b (fun p => sub3 K (a p) (b p)) r) := by
  have ha : ∀ p, addF K b (fun p => sub3 K (a p) (b p)) p = a p := fun p => add_sub3 K (b p) (a p)
  have e := Nl_diff K l δ ι k b (fun p => sub3 K (a p) (b p)) r
  rw [Nl_congr K l δ ι k _ a _ a r ha ha,
    Nl_congr K l δ ι k (fun p => sub3 K (a p) (b p)) (fun p => sub3 K (a p) (b p)) _ a r (fun _ => rfl) ha] at e
  rw [e]
  generalize Nl K l δ ι k b b r = A; generalize Nl K l δ ι k (fun p => sub3 K (a p) (b p)) a r = B
  generalize Nl K l δ ι k b (fun p => sub3 K (a p) (b p)) r = C
  apply v3_ext
  · show K.add (K.add (K.add A.x B.x) C.x) (K.neg A.x) = K.add B.x C.x
    lib_ring
  · show K.add (K.add (K.add A.y B.y) C.y) (K.neg A.y) = K.add B.y C.y
    lib_ring
  · show K.add (K.add (K.add A.z B.z) C.z) (K.neg A.z) = K.add B.z C.z
    lib_ring

theorem proj_sub (κ : R) (k v w : V3 R) : sub3 K (proj K κ k v) (proj K κ k w) = proj K κ k (sub3 K v w) := by
  cases k with
  | mk k1 k2 k3 => cases v with
    | mk v1 v2 v3 => cases w with
      | mk w1 w2 w3 =>
        apply v3_ext
        · show K.add (K.add v1 (K.neg (K.mul (K.mul (K.add (K.add (K.mul k1 v1) (K.mul k2 v2)) (K.mul k3 v3)) κ) k1)))
              (K.neg (K.add w1 (K.neg (K.mul (K.mul (K.add (K.add (K.mul k1 w1) (K.mul k2 w2)) (K.mul k3 w3)) κ) k1))))
            = K.add (K.add v1 (K.neg w1)) (K.neg (K.mul (K.mul (K.add (K.add (K.mul k1 (K.add v1 (K.neg w1)))
                (K.mul k2 (K.add v2 (K.neg w2)))) (K.mul k3 (K.add v3 (K.neg w3)))) κ) k1))
          lib_ring
        · show K.add (K.add v2 (K.neg (K.mul (K.mul (K.add (K.add (K.mul k1 v1) (K.mul k2 v2)) (K.mul k3 v3)) κ) k2)))
              (K.neg (K.add w2 (K.neg (K.mul (K.mul (K.add (K.add (K.mul k1 w1) (K.mul k2 w2)) (K.mul k3 w3)) κ) k2))))
            = K.add (K.add v2 (K.neg w2)) (K.neg (K.mul (K.mul (K.add (K.add (K.mul k1 (K.add v1 (K.neg w1)))
                (K.mul k2 (K.add v2 (K.neg w2)))) (K.mul k3 (K.add v3 (K.neg w3)))) κ) k2))
          lib_ring
        · show K.add (K.add v3 (K.neg (K.mul (K.mul (K.add (K.add (K.mul k1 v1) (K.mul k2 v2)) (K.mul k3 v3)) κ) k3)))
              (K.neg (K.add w3 (K.neg (K.mul (K.mul (K.add (K.add (K.mul k1 w1) (K.mul k2 w2)) (K.mul k3 w3)) κ) k3))))
            = K.add (K.add v3 (K.neg w3)) (K.neg (K.mul (K.mul (K.add (K.add (K.mul k1 (K.add v1 (K.neg w1)))
                (K.mul k2 (K.add v2 (K.neg w2)))) (K.mul k3 (K.add v3 (K.neg w3)))) κ) k3))
          lib_ring

theorem sq_add_le (X Y : V3 R) :
    Le K P (dot3 K (add3 K X Y) (add3 K X Y)) (K.add (K.mul (K.add K.one K.one) (dot3 K X X)) (K.mul (K.add K.one K.one) (dot3 K Y Y))) := by
  refine ⟨dot3 K (sub3 K X Y) (sub3 K X Y), dot3_nn K P _, ?_⟩
  show K.add (K.add (K.add (K.mul (K.add X.x Y.x) (K.add X.x Y.x)) (K.mul (K.add X.y Y.y) (K.add X.y Y.y))) (K.mul (K.add X.z Y.z) (K.add X.z Y.z)))
      (K.add (K.add (K.mul (K.add X.x (K.neg Y.x)) (K.add X.x (K.neg Y.x))) (K.mul (K.add X.y (K.neg Y.y)) (K.add X.y (K.neg Y.y))))
        (K.mul (K.add X.z (K.neg Y.z)) (K.add X.z (K.neg Y.z))))
    = K.add (K.mul (K.add K.one K.one) (K.add (K.add (K.mul X.x X.x) (K.mul X.y X.y)) (K.mul X.z X.z)))
      (K.mul (K.add K.one K.one) (K.add (K.add (K.mul Y.x Y.x) (K.mul Y.y Y.y)) (K.mul Y.z Y.z)))
  lib_ring

theorem lip_mode (l : List I) (δ : I → I → I → R) (ι : R) (k a b : I → V3 R) (κ : R) (r : I)
    (hδ : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one) (hκ : P.nn κ) (hκk : K.mul (dot3 K (k r) (k r)) κ = K.one) :
    Le K P (dot3 K (sub3 K (proj K κ (k r) (Nl K l δ ι k a a r)) (proj K κ (k r) (Nl K l δ ι k b b r)))
        (sub3 K (proj K κ (k r) (Nl K l δ ι k a a r)) (proj K κ (k r) (Nl K l δ ι k b b r))))
      (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => dot3 K (sub3 K (a p) (b p)) (sub3 K (a p) (b p))) l)
          (lsum K (fun q => dot3 K (k q) (k q)) l))) (lsum K (fun _ => lsum K (fun q => dot3 K (a q) (a q)) l) l)))
        (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => dot3 K (b p) (b p)) l)
          (lsum K (fun q => dot3 K (k q) (k q)) l))) (lsum K (fun _ => lsum K (fun q => dot3 K (sub3 K (a q) (b q)) (sub3 K (a q) (b q))) l) l)))) := by
  rw [proj_sub, Nl_sub]
  have two_nn : P.nn (K.add K.one K.one) := P.nn_add _ _ (StepStab.one_nn K P) (StepStab.one_nn K P)
  have f1 := le_mul_nn K P _ _ _ two_nn (force_mode K P l δ ι k (fun p => sub3 K (a p) (b p)) a r hδ)
  have f2 := le_mul_nn K P _ _ _ two_nn (force_mode K P l δ ι k b (fun p => sub3 K (a p) (b p)) r hδ)
  exact le_trans' K P _ _ _ (proj_le K P κ (k r) _ hκ hκk)
    (le_trans' K P _ _ _ (sq_add_le K P _ _) (le_add' K P _ _ _ _ f1 f2))

end Gen

end ForceLip

#print axioms ForceLip.Nl_congr
#print axioms ForceLip.add_sub3
#print axioms ForceLip.Nl_sub
#print axioms ForceLip.proj_sub
#print axioms ForceLip.sq_add_le
#print axioms ForceLip.lip_mode
