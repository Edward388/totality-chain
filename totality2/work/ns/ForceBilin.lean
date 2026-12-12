/-
  ns/ForceBilin.lean — T37 cycle 918 (goal G614): the Galerkin force N(u, v) of GalerkinForce is bilinear, over any
  commutative ring:
    Nl_add_left    N(u₁ + u₂, v) = N(u₁, v) + N(u₂, v)
    Nl_add_right   N(u, v₁ + v₂) = N(u, v₁) + N(u, v₂)
    Nl_diff        N(a, a) = N(b, b) + N(a − b, a) + N(b, a − b)   (with a = b + d)
  so the difference of two forces is controlled by ForceBound.force_mode applied to N(d, a) and N(b, d): the first
  step of continuous dependence (discrete uniqueness/stability) for the projected 3D scheme.

  Lean 4 core plus ns/GalerkinForce (Nl, coef), NSChain (lsum lemmas), lib/RingTac.
-/
import ns.GalerkinForce

namespace ForceBilin
open DetChain NSChain LibRing FourierGalerkin GalerkinForce

section Gen
variable {R : Type} (K : CRing R) {I : Type}

def addF (u w : I → V3 R) : I → V3 R := fun p => add3 K (u p) (w p)

theorem lsum2_add (l : List I) (f g : I → I → R) :
    lsum K (fun p => lsum K (fun q => K.add (f p q) (g p q)) l) l
      = K.add (lsum K (fun p => lsum K (fun q => f p q) l) l) (lsum K (fun p => lsum K (fun q => g p q) l) l) := by
  rw [← lsum_add]
  apply lsum_ext; intro p
  exact lsum_add K _ _ l

theorem v3_ext (a b : V3 R) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b
  cases hx; cases hy; cases hz; rfl

theorem Nl_add_left (l : List I) (δ : I → I → I → R) (ι : R) (k u₁ u₂ v : I → V3 R) (r : I) :
    Nl K l δ ι k (addF K u₁ u₂) v r = add3 K (Nl K l δ ι k u₁ v r) (Nl K l δ ι k u₂ v r) := by
  have hc : ∀ p q, coef K δ ι k (addF K u₁ u₂) p q r = K.add (coef K δ ι k u₁ p q r) (coef K δ ι k u₂ p q r) := by
    intro p q
    show K.mul (δ p q r) (K.mul ι (dot3 K (add3 K (u₁ p) (u₂ p)) (k q)))
      = K.add (K.mul (δ p q r) (K.mul ι (dot3 K (u₁ p) (k q)))) (K.mul (δ p q r) (K.mul ι (dot3 K (u₂ p) (k q))))
    rw [dot3_comm K (add3 K (u₁ p) (u₂ p)), dot3_add, dot3_comm K (k q), dot3_comm K (k q)]
    generalize dot3 K (u₁ p) (k q) = e1; generalize dot3 K (u₂ p) (k q) = e2
    lib_ring
  apply v3_ext
  · show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k (addF K u₁ u₂) p q r) (v q).x) l) l
      = K.add (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u₁ p q r) (v q).x) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u₂ p q r) (v q).x) l) l)
    rw [← lsum2_add]; apply lsum_ext; intro p; apply lsum_ext; intro q; rw [hc]; lib_ring
  · show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k (addF K u₁ u₂) p q r) (v q).y) l) l
      = K.add (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u₁ p q r) (v q).y) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u₂ p q r) (v q).y) l) l)
    rw [← lsum2_add]; apply lsum_ext; intro p; apply lsum_ext; intro q; rw [hc]; lib_ring
  · show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k (addF K u₁ u₂) p q r) (v q).z) l) l
      = K.add (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u₁ p q r) (v q).z) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u₂ p q r) (v q).z) l) l)
    rw [← lsum2_add]; apply lsum_ext; intro p; apply lsum_ext; intro q; rw [hc]; lib_ring

theorem Nl_add_right (l : List I) (δ : I → I → I → R) (ι : R) (k u v₁ v₂ : I → V3 R) (r : I) :
    Nl K l δ ι k u (addF K v₁ v₂) r = add3 K (Nl K l δ ι k u v₁ r) (Nl K l δ ι k u v₂ r) := by
  apply v3_ext
  · show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (K.add (v₁ q).x (v₂ q).x)) l) l
      = K.add (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v₁ q).x) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v₂ q).x) l) l)
    rw [← lsum2_add]; apply lsum_ext; intro p; apply lsum_ext; intro q; exact K.distrib _ _ _
  · show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (K.add (v₁ q).y (v₂ q).y)) l) l
      = K.add (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v₁ q).y) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v₂ q).y) l) l)
    rw [← lsum2_add]; apply lsum_ext; intro p; apply lsum_ext; intro q; exact K.distrib _ _ _
  · show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (K.add (v₁ q).z (v₂ q).z)) l) l
      = K.add (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v₁ q).z) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v₂ q).z) l) l)
    rw [← lsum2_add]; apply lsum_ext; intro p; apply lsum_ext; intro q; exact K.distrib _ _ _

/-- With a = b + d: N(a, a) = N(b, b) + N(d, a) + N(b, d). -/
theorem Nl_diff (l : List I) (δ : I → I → I → R) (ι : R) (k b d : I → V3 R) (r : I) :
    Nl K l δ ι k (addF K b d) (addF K b d) r
      = add3 K (add3 K (Nl K l δ ι k b b r) (Nl K l δ ι k d (addF K b d) r)) (Nl K l δ ι k b d r) := by
  rw [Nl_add_left, Nl_add_right K l δ ι k b b d]
  generalize Nl K l δ ι k b b r = A; generalize Nl K l δ ι k b d r = B; generalize Nl K l δ ι k d (addF K b d) r = C
  apply v3_ext
  · show K.add (K.add A.x B.x) C.x = K.add (K.add A.x C.x) B.x
    lib_ring
  · show K.add (K.add A.y B.y) C.y = K.add (K.add A.y C.y) B.y
    lib_ring
  · show K.add (K.add A.z B.z) C.z = K.add (K.add A.z C.z) B.z
    lib_ring

end Gen

end ForceBilin

#print axioms ForceBilin.lsum2_add
#print axioms ForceBilin.v3_ext
#print axioms ForceBilin.Nl_add_left
#print axioms ForceBilin.Nl_add_right
#print axioms ForceBilin.Nl_diff
