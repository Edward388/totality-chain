/-
  ns/PassiveZW.lean — T37 map step 2½D-H1 (first piece): the weighted Crank–Nicolson identity for the z-part
  θ = a_z. For any weights W (for the H¹ bound W_r = |k_r|²) every CN step satisfies
      Σ W θ'² + hν Σ W w (θ' + θ)² = Σ W θ² + h Σ W (θ' + θ) F_z,
  summed from the per-mode identity of ns/Enstrophy2D (per_mode). The production term Σ W (θ' + θ) F_z no longer
  vanishes for W ≠ 1 (it does for W = 1, ns/PassiveZ); it is the gradient-growth term of the H¹ estimate.
    wsum, z_enstW
  Lean 4 core plus ns/PassiveZ.
-/
import ns.PassiveZ

namespace PassiveZW
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Embed2D GalerkinForce LerayProj LerayProj2 PlanarCN
  PlanarInv PassiveZ

section Ring
variable {R : Type} (K : CRing R) {I : Type}

/-- Summing a per-mode identity A' = A − hνY + hP with weights W. -/
theorem wsum (W A A' Y P : I → R) (h ν : R)
    (hm : ∀ r, A' r = K.add (A r) (K.add (K.neg (K.mul h (K.mul ν (Y r)))) (K.mul h (P r)))) :
    ∀ l : List I,
    K.add (lsum K (fun r => K.mul (W r) (A' r)) l) (K.mul (K.mul h ν) (lsum K (fun r => K.mul (W r) (Y r)) l))
    = K.add (lsum K (fun r => K.mul (W r) (A r)) l) (K.mul h (lsum K (fun r => K.mul (W r) (P r)) l))
  | [] => by
    show K.add K.zero (K.mul (K.mul h ν) K.zero) = K.add K.zero (K.mul h K.zero)
    lib_ring
  | r :: l => by
    have ih := wsum W A A' Y P h ν hm l
    show K.add (K.add (K.mul (W r) (A' r)) (lsum K (fun r => K.mul (W r) (A' r)) l))
        (K.mul (K.mul h ν) (K.add (K.mul (W r) (Y r)) (lsum K (fun r => K.mul (W r) (Y r)) l))) =
      K.add (K.add (K.mul (W r) (A r)) (lsum K (fun r => K.mul (W r) (A r)) l))
        (K.mul h (K.add (K.mul (W r) (P r)) (lsum K (fun r => K.mul (W r) (P r)) l)))
    rw [hm r]
    revert ih
    generalize lsum K (fun r => K.mul (W r) (A' r)) l = S1
    generalize lsum K (fun r => K.mul (W r) (Y r)) l = S2
    generalize lsum K (fun r => K.mul (W r) (A r)) l = S3
    generalize lsum K (fun r => K.mul (W r) (P r)) l = S4
    intro ih
    generalize A r = x
    generalize Y r = y
    generalize P r = p
    generalize W r = ww
    have e1 : K.add (K.add (K.mul ww (K.add x (K.add (K.neg (K.mul h (K.mul ν y))) (K.mul h p)))) S1)
        (K.mul (K.mul h ν) (K.add (K.mul ww y) S2)) =
        K.add (K.add (K.mul ww x) (K.mul h (K.mul ww p))) (K.add S1 (K.mul (K.mul h ν) S2)) := by
      lib_ring
    rw [e1, ih]
    lib_ring

/-- **Weighted CN identity of the z-part.** -/
theorem z_enstW (W w : I → R) (h ν : R) (a a' F : I → V3 R) (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r))
    (l : List I) :
    K.add (lsum K (fun r => K.mul (W r) (K.mul (a' r).z (a' r).z)) l)
      (K.mul (K.mul h ν) (lsum K (fun r => K.mul (W r)
        (K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z)))) l))
    = K.add (lsum K (fun r => K.mul (W r) (K.mul (a r).z (a r).z)) l)
      (K.mul h (lsum K (fun r => K.mul (W r) (K.mul (K.add (a' r).z (a r).z) (F r).z)) l)) :=
  wsum K W (fun r => K.mul (a r).z (a r).z) (fun r => K.mul (a' r).z (a' r).z)
    (fun r => K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z)))
    (fun r => K.mul (K.add (a' r).z (a r).z) (F r).z) h ν
    (fun r => per_mode K (a r).z (a' r).z (w r) (F r).z h ν (st r).2.2) l

end Ring
end PassiveZW

#print axioms PassiveZW.wsum
#print axioms PassiveZW.z_enstW
