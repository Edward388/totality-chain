/-
  ns/ZYoung.lean — T37 map step 2½D-H1 (piece -3b): the Young form of the weighted CN identity of the z-part
  θ = a_z with weight W = w = |k|², over any cone:
      2ν Σ w θ'² + hν² Σ w² (θ' + θ)² ≤ 2ν Σ w θ² + h Σ F_z²,
  from PassiveZW.z_enstW and the square |νw(θ' + θ) − F_z|² ≥ 0 (as CNYoung.cn_young for the full field).
  With the horizontal force bound Σ F_z² ≤ C·(norms of the planar flow)·Σ w(θ' + θ)² (ns/NlHoriz + ForceAgmon,
  step -3c) this is the H¹ step of θ.
    young_z, z_young
  Lean 4 core plus ns/PassiveZW, ns/CNYoung. Proofs by hand.
-/
import ns.PassiveZW
import ns.CNYoung

namespace ZYoung
open DetChain NSChain LibRing FourierGalerkin LerayProj PlanarCN PassiveZW CNYoung

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

/-- 2ν w θ f ≤ ν² w² θ² + f² (the square (νwθ − f)²). -/
theorem young_z (ν w θ f : R) :
    Le K P (K.mul (K.add ν ν) (K.mul w (K.mul θ f)))
      (K.add (K.mul (K.mul ν ν) (K.mul w (K.mul w (K.mul θ θ)))) (K.mul f f)) := by
  refine ⟨K.mul (K.add (K.mul (K.mul ν w) θ) (K.neg f)) (K.add (K.mul (K.mul ν w) θ) (K.neg f)), P.nn_sq _, ?_⟩
  lib_ring

/-- **Young form of the z-part H¹ identity.** -/
theorem z_young (w : I → R) (h ν : R) (hh : P.nn h) (a a' F : I → V3 R)
    (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r)) (l : List I) :
    Le K P (K.add (K.mul (K.add ν ν) (lsum K (fun r => K.mul (w r) (K.mul (a' r).z (a' r).z)) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (w r)
          (K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z)))) l)))
      (K.add (K.mul (K.add ν ν) (lsum K (fun r => K.mul (w r) (K.mul (a r).z (a r).z)) l))
        (K.mul h (lsum K (fun r => K.mul (F r).z (F r).z) l))) := by
  have e := z_enstW K w w h ν a a' F st l
  have y := lsum_le2 K P _ _ (fun r => young_z K P ν (w r) (K.add (a' r).z (a r).z) (F r).z) l
  rw [lsum_mul_left, lsum_add, lsum_mul_left] at y
  have yh := le_mul_nn' K P h _ _ hh y
  revert e yh
  generalize lsum K (fun r => K.mul (w r) (K.mul (a' r).z (a' r).z)) l = Z1
  generalize lsum K (fun r => K.mul (w r) (K.mul (a r).z (a r).z)) l = Z0
  generalize lsum K (fun r => K.mul (F r).z (F r).z) l = FF
  generalize lsum K (fun r => K.mul (w r)
    (K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z)))) l = A
  generalize lsum K (fun r => K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (F r).z)) l = S
  intro e yh
  apply cancel_le K P _ _ (K.mul (K.mul h (K.mul ν ν)) A)
  match yh with
  | ⟨d, hd, ed⟩ =>
    refine ⟨d, hd, ?_⟩
    have key : K.add (K.add (K.add (K.mul (K.add ν ν) Z1) (K.mul (K.mul h (K.mul ν ν)) A)) (K.mul (K.mul h (K.mul ν ν)) A)) d
        = K.add (K.add (K.add (K.add (K.mul (K.add ν ν) Z0) (K.mul h FF)) (K.mul (K.mul h (K.mul ν ν)) A))
            (K.mul (K.add ν ν) (K.add (K.add Z1 (K.mul (K.mul h ν) A)) (K.neg (K.add Z0 (K.mul h S))))))
          (K.add (K.add (K.mul h (K.mul (K.add ν ν) S)) d) (K.neg (K.mul h (K.add (K.mul (K.mul ν ν) A) FF)))) := by
      lib_ring
    rw [key, e, ed]
    lib_ring

end Gen
end ZYoung

#print axioms ZYoung.young_z
#print axioms ZYoung.z_young
