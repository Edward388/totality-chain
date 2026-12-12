/-
  ns/Planar3D.lean — T37 goal s6g route (2), structured class, second piece: the planar class in the 3D
  Fourier–Galerkin frame, stated with the velocities themselves.
  Wave vectors k_p = (k2_p, 0); velocities u_p with zero z-part and u_p · k_p = 0; κ_p |k2_p|² = 1.
    planar_repr   u_p = ψ_p k_p^⊥ with ψ_p = κ_p J(k2_p, (u_p.x, u_p.y))
    B_ext         B depends on u, v, w only through their values (pointwise congruence, no funext)
    enst_planar   B(k, u, u, |k|²u) = 0 for every planar divergence-free field
    force_z       the Galerkin force of a field with zero z-parts has zero z-part

  Lean 4 core plus ns/Embed2D, ns/GalerkinForce, lib/RingTac. Proofs by hand.
-/
import ns.Embed2D
import ns.GalerkinForce

namespace Planar3D
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Galerkin2D Embed2D GalerkinForce

section Ring
variable {R : Type} (K : CRing R) {I : Type}

def flat (u : V3 R) : V2 R := ⟨u.x, u.y⟩

theorem v3_ext : ∀ a b : V3 R, a.x = b.x → a.y = b.y → a.z = b.z → a = b
  | ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, h1, h2, h3 => by
    rw [show a1 = b1 from h1, show a2 = b2 from h2, show a3 = b3 from h3]

theorem planar_repr (κ : R) (k : V2 R) (u : V3 R) (hκ : K.mul κ (n2 K k) = K.one) (hz : u.z = K.zero)
    (hdiv : K.add (K.mul u.x k.x) (K.mul u.y k.y) = K.zero) :
    perp K (K.mul κ (J K k (flat u))) k = u := by
  have ex : K.neg (K.mul (K.mul κ (J K k (flat u))) k.y)
      = K.add (K.mul u.x (K.mul κ (n2 K k))) (K.neg (K.mul (K.mul κ k.x) (K.add (K.mul u.x k.x) (K.mul u.y k.y)))) := by
    show K.neg (K.mul (K.mul κ (K.add (K.mul k.x u.y) (K.neg (K.mul k.y u.x)))) k.y)
      = K.add (K.mul u.x (K.mul κ (K.add (K.mul k.x k.x) (K.mul k.y k.y))))
          (K.neg (K.mul (K.mul κ k.x) (K.add (K.mul u.x k.x) (K.mul u.y k.y))))
    generalize k.x = a
    generalize k.y = b
    generalize u.x = c
    generalize u.y = d
    lib_ring
  have ey : K.mul (K.mul κ (J K k (flat u))) k.x
      = K.add (K.mul u.y (K.mul κ (n2 K k))) (K.neg (K.mul (K.mul κ k.y) (K.add (K.mul u.x k.x) (K.mul u.y k.y)))) := by
    show K.mul (K.mul κ (K.add (K.mul k.x u.y) (K.neg (K.mul k.y u.x)))) k.x
      = K.add (K.mul u.y (K.mul κ (K.add (K.mul k.x k.x) (K.mul k.y k.y))))
          (K.neg (K.mul (K.mul κ k.y) (K.add (K.mul u.x k.x) (K.mul u.y k.y))))
    generalize k.x = a
    generalize k.y = b
    generalize u.x = c
    generalize u.y = d
    lib_ring
  rw [hdiv, hκ] at ex
  rw [hdiv, hκ] at ey
  have cx : K.add (K.mul u.x K.one) (K.neg (K.mul (K.mul κ k.x) K.zero)) = u.x := by
    generalize u.x = c
    generalize K.mul κ k.x = e
    lib_ring
  have cy : K.add (K.mul u.y K.one) (K.neg (K.mul (K.mul κ k.y) K.zero)) = u.y := by
    generalize u.y = c
    generalize K.mul κ k.y = e
    lib_ring
  apply v3_ext
  · exact ex.trans cx
  · exact ey.trans cy
  · exact hz.symm

theorem B_ext (l : List I) (δ : I → I → I → R) (ι : R) (k u v w u' v' w' : I → V3 R)
    (hu : ∀ p, u p = u' p) (hv : ∀ p, v p = v' p) (hw : ∀ p, w p = w' p) :
    B K l δ ι k u v w = B K l δ ι k u' v' w' := by
  unfold B
  apply lsum_ext; intro p
  apply lsum_ext; intro q
  apply lsum_ext; intro r
  rw [hu p, hv q, hw r]

/-- **Planar divergence-free fields have zero enstrophy production in the 3D frame.** -/
theorem enst_planar (k2 : I → V2 R) (κ : I → R) (δ : I → I → I → R) (ι : R) (u : I → V3 R) (l : List I)
    (hκ : ∀ p, K.mul (κ p) (n2 K (k2 p)) = K.one) (hz : ∀ p, (u p).z = K.zero)
    (hdiv : ∀ p, K.add (K.mul (u p).x (k2 p).x) (K.mul (u p).y (k2 p).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r)))
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero) :
    B K l δ ι (fun p => emb K (k2 p)) u u (fun r => sc K (n2 K (k2 r)) (u r)) = K.zero := by
  have hr : ∀ p, u p = perp K (K.mul (κ p) (J K (k2 p) (flat (u p)))) (k2 p) := fun p =>
    (planar_repr K (κ p) (k2 p) (u p) (hκ p) (hz p) (hdiv p)).symm
  exact (B_ext K l δ ι _ u u (fun r => sc K (n2 K (k2 r)) (u r))
    (fun p => perp K (K.mul (κ p) (J K (k2 p) (flat (u p)))) (k2 p))
    (fun p => perp K (K.mul (κ p) (J K (k2 p) (flat (u p)))) (k2 p))
    (fun r => sc K (n2 K (k2 r)) (perp K (K.mul (κ r) (J K (k2 r) (flat (u r)))) (k2 r)))
    hr hr (fun r => congrArg (sc K (n2 K (k2 r))) (hr r))).trans
    (enst_embed K k2 δ ι (fun p => K.mul (κ p) (J K (k2 p) (flat (u p)))) l hs1 hsw htri h6)

theorem lsum_zero_of (f : I → R) (h : ∀ i, f i = K.zero) (l : List I) : lsum K f l = K.zero :=
  (lsum_ext K f (fun _ => K.zero) h l).trans (lsum_zero K l)

/-- **The force keeps the plane**: zero z-parts in v give a zero z-part in N. -/
theorem force_z (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (hz : ∀ q, (v q).z = K.zero) (r : I) :
    (Nl K l δ ι k u v r).z = K.zero :=
  lsum_zero_of K _ (fun p => lsum_zero_of K _ (fun q => by rw [hz q]; exact mul_zero K _) l) l

end Ring
end Planar3D

#print axioms Planar3D.v3_ext
#print axioms Planar3D.planar_repr
#print axioms Planar3D.B_ext
#print axioms Planar3D.enst_planar
#print axioms Planar3D.lsum_zero_of
#print axioms Planar3D.force_z
