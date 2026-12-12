/-
  ns/ZPar.lean — T37 map step 2½D-H1 (piece -4a): the vertical mass of s = a' + a in the one-step H¹ inequality
  of ns/ZH1Step is absorbed by the two endpoint masses (parallelogram):
      Σ w |zf s|² ≤ 2 Σ w θ'² + 2 Σ w θ²,     θ = a_z, θ' = a'_z,  w ≥ 0.
    par_mode, lsum_two, z_par
  Lean 4 core plus ns/PassiveZ, ns/CNYoung. Proofs by hand.
-/
import ns.PassiveZ
import ns.CNYoung

namespace ZPar
open DetChain NSChain LibRing FourierGalerkin PassiveZ CNYoung

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

/-- w|zf s|² ≤ w(2θ'² + 2θ²) for one mode. -/
theorem par_mode (w : R) (hw : P.nn w) (a a' : I → V3 R) (r : I) :
    Le K P (K.mul w (dot3 K (zf K (fun p => add3 K (a' p) (a p)) r) (zf K (fun p => add3 K (a' p) (a p)) r)))
      (K.add (K.mul (K.add K.one K.one) (K.mul w (K.mul (a' r).z (a' r).z)))
        (K.mul (K.add K.one K.one) (K.mul w (K.mul (a r).z (a r).z)))) := by
  refine ⟨K.mul w (K.mul (K.add (a' r).z (K.neg (a r).z)) (K.add (a' r).z (K.neg (a r).z))),
    P.nn_mul _ _ hw (P.nn_sq _), ?_⟩
  show K.add (K.mul w (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero))
      (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z))))
      (K.mul w (K.mul (K.add (a' r).z (K.neg (a r).z)) (K.add (a' r).z (K.neg (a r).z))))
    = K.add (K.mul (K.add K.one K.one) (K.mul w (K.mul (a' r).z (a' r).z)))
        (K.mul (K.add K.one K.one) (K.mul w (K.mul (a r).z (a r).z)))
  generalize (a' r).z = x
  generalize (a r).z = y
  lib_ring

/-- Σ (c·f + c·g) = c·Σf + c·Σg. -/
theorem lsum_two (c : R) (f g : I → R) : ∀ l : List I,
    lsum K (fun r => K.add (K.mul c (f r)) (K.mul c (g r))) l = K.add (K.mul c (lsum K f l)) (K.mul c (lsum K g l))
  | [] => by
    show K.zero = K.add (K.mul c K.zero) (K.mul c K.zero)
    lib_ring
  | r :: l => by
    show K.add (K.add (K.mul c (f r)) (K.mul c (g r))) (lsum K (fun r => K.add (K.mul c (f r)) (K.mul c (g r))) l)
      = K.add (K.mul c (K.add (f r) (lsum K f l))) (K.mul c (K.add (g r) (lsum K g l)))
    rw [lsum_two c f g l]
    generalize lsum K f l = u
    generalize lsum K g l = v
    lib_ring

/-- **Σ w|zf s|² ≤ 2Σwθ'² + 2Σwθ².** -/
theorem z_par (w : I → R) (hw : ∀ r, P.nn (w r)) (a a' : I → V3 R) (l : List I) :
    Le K P (lsum K (fun q => K.mul (w q) (dot3 K (zf K (fun p => add3 K (a' p) (a p)) q)
        (zf K (fun p => add3 K (a' p) (a p)) q))) l)
      (K.add (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (w r) (K.mul (a' r).z (a' r).z)) l))
        (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (w r) (K.mul (a r).z (a r).z)) l))) := by
  rw [← lsum_two K (K.add K.one K.one) (fun r => K.mul (w r) (K.mul (a' r).z (a' r).z))
    (fun r => K.mul (w r) (K.mul (a r).z (a r).z)) l]
  exact lsum_le2 K P _ _ (fun r => par_mode K P (w r) (hw r) a a' r) l

end Gen
end ZPar

#print axioms ZPar.par_mode
#print axioms ZPar.lsum_two
#print axioms ZPar.z_par
