/-
  ns/ZForce.lean — T37 map step 2½D-H1 (piece -3c): for wave vectors with zero vertical part, (k_p)_z = 0, the
  vertical component of the projected force is the vertical force of the horizontal flow on θ:
      (P_r Nl(s, s))_z = Nl(hz s, zf s)_z,
  hence Σ F_z² ≤ Σ |Nl(hz s, zf s)|², the quantity bounded by ForceAgmon.force_agmon with u = hz s (the planar
  flow alone) and v = zf s (Σ w|v|² = Σ w θ²).
    dot_hk, nl_horiz_k, projz_k, z_le, fz_eq, fz_le
  Lean 4 core plus ns/NlHoriz, ns/CNYoung. Proofs by hand.
-/
import ns.NlHoriz
import ns.CNYoung

namespace ZForce
open DetChain NSChain LibRing FourierGalerkin GalerkinForce LerayProj PassiveZ NlHoriz CNYoung PlanarCN

section Gen
variable {R : Type} (K : CRing R) {I : Type}

theorem dot_hk (s : I → V3 R) (p : I) (k : V3 R) (hk : k.z = K.zero) : dot3 K (s p) k = dot3 K (hz K s p) k := by
  show K.add (K.add (K.mul (s p).x k.x) (K.mul (s p).y k.y)) (K.mul (s p).z k.z)
    = K.add (K.add (K.mul (s p).x k.x) (K.mul (s p).y k.y)) (K.mul K.zero k.z)
  rw [hk]
  generalize (s p).x = a
  generalize (s p).y = b
  generalize (s p).z = c
  generalize k.x = d
  generalize k.y = e
  lib_ring

/-- With (k_q)_z = 0 the force sees only the horizontal part of the advecting field. -/
theorem nl_horiz_k (l : List I) (δ : I → I → I → R) (ι : R) (k s v : I → V3 R) (hk : ∀ q, (k q).z = K.zero)
    (r : I) : Nl K l δ ι k s v r = Nl K l δ ι k (hz K s) v r :=
  nl_congr K l δ ι k s (hz K s) v r (fun p q => by
    unfold coef
    rw [dot_hk K s p (k q) (hk q)])

/-- The Leray projection keeps the vertical component when k_z = 0. -/
theorem projz_k (κ : R) (k N : V3 R) (hk : k.z = K.zero) : (proj K κ k N).z = N.z := by
  show K.add N.z (K.neg (K.mul (K.mul (dot3 K k N) κ) k.z)) = N.z
  rw [hk]
  generalize N.z = z
  generalize K.mul (dot3 K k N) κ = c
  lib_ring

theorem z_le (P : Cone K) (N : V3 R) : Le K P (K.mul N.z N.z) (dot3 K N N) := by
  refine ⟨K.add (K.mul N.x N.x) (K.mul N.y N.y), P.nn_add _ _ (P.nn_sq _) (P.nn_sq _), ?_⟩
  show K.add (K.mul N.z N.z) (K.add (K.mul N.x N.x) (K.mul N.y N.y))
    = K.add (K.add (K.mul N.x N.x) (K.mul N.y N.y)) (K.mul N.z N.z)
  generalize N.x = a
  generalize N.y = b
  generalize N.z = c
  lib_ring

/-- (P_r Nl(s, s))_z = Nl(hz s, zf s)_z. -/
theorem fz_eq (l : List I) (δ : I → I → I → R) (ι : R) (k s : I → V3 R) (κ : I → R)
    (hk : ∀ q, (k q).z = K.zero) (r : I) :
    (proj K (κ r) (k r) (Nl K l δ ι k s s r)).z = (Nl K l δ ι k (hz K s) (zf K s) r).z :=
  by
    have e1 : (Nl K l δ ι k s s r).z = (Nl K l δ ι k s (zf K s) r).z := rfl
    have e2 : (Nl K l δ ι k s (zf K s) r).z = (Nl K l δ ι k (hz K s) (zf K s) r).z :=
      congrArg V3.z (nl_horiz_k K l δ ι k s (zf K s) hk r)
    exact (projz_k K (κ r) (k r) _ (hk r)).trans (e1.trans e2)

/-- **Σ F_z² ≤ Σ |Nl(hz s, zf s)|².** -/
theorem fz_le (P : Cone K) (l : List I) (δ : I → I → I → R) (ι : R) (k s : I → V3 R) (κ : I → R)
    (hk : ∀ q, (k q).z = K.zero) :
    Le K P (lsum K (fun r => K.mul (proj K (κ r) (k r) (Nl K l δ ι k s s r)).z
        (proj K (κ r) (k r) (Nl K l δ ι k s s r)).z) l)
      (lsum K (fun r => dot3 K (Nl K l δ ι k (hz K s) (zf K s) r) (Nl K l δ ι k (hz K s) (zf K s) r)) l) :=
  lsum_le2 K P _ _ (fun r => by
    rw [fz_eq K l δ ι k s κ hk r]
    exact z_le K P _) l

end Gen
end ZForce

#print axioms ZForce.dot_hk
#print axioms ZForce.nl_horiz_k
#print axioms ZForce.projz_k
#print axioms ZForce.z_le
#print axioms ZForce.fz_eq
#print axioms ZForce.fz_le
