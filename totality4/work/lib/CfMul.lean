/-
  lib/CfMul.lean — T46 shared library: coefficients of sums and products of coefficient lists
  (lib/Poly addP, mulP) in the indexing of lib/SylvRes.cf (any commutative ring).
    cf_addP       cf (p + q) k = cf p k + cf q k
    cf_mulP       cf (p q) k = Σ_(i ≤ k) cf p i · cf q (k − i)
    demo_cf       an Int check by rfl
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SylvScal
import lib.ResMulB

namespace LibCfMul
open DetChain LibRing LibSum LibSemi LibPoly LibSylvRes LibSylvScal

variable {R : Type} (K : CRing R)

theorem cf_addP : ∀ (p q : List R) (k : Nat), cf K (addP K p q) k = K.add (cf K p k) (cf K q k)
  | [], q, k => by show cf K q k = K.add K.zero (cf K q k); lib_ring
  | a :: p, [], k => by show cf K (a :: p) k = K.add (cf K (a :: p) k) K.zero; lib_ring
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, k + 1 => cf_addP p q k

/-- **Coefficients of a product: cf (p q) k = Σ_(i ≤ k) p_i q_(k−i).** -/
theorem cf_mulP (q : List R) : ∀ (p : List R) (k : Nat),
    cf K (mulP K p q) k = sum (toSemi K) (fun i => K.mul (cf K p i) (cf K q (k - i))) (rng (k + 1))
  | [], k => by
    show K.zero = _
    exact (LibResMulB.sum_none K _ (k + 1) (fun i _ => by show K.mul K.zero _ = K.zero; lib_ring)).symm
  | a :: p, 0 => by
    show cf K (addP K (mulC K a q) (K.zero :: mulP K p q)) 0 = _
    rw [cf_addP, cf_mulC, LibBinom.sum_rng_one]
    show K.add (K.mul a (cf K q 0)) K.zero = K.mul a (cf K q 0)
    lib_ring
  | a :: p, k + 1 => by
    show cf K (addP K (mulC K a q) (K.zero :: mulP K p q)) (k + 1) = _
    rw [cf_addP, cf_mulC, LibResMulB.sum_first K _ (k + 1)]
    show K.add (K.mul a (cf K q (k + 1))) (cf K (mulP K p q) k) = K.add (K.mul a (cf K q (k + 1 - 0))) _
    rw [cf_mulP q p k]
    refine congrArg (K.add _) (sum_ext (toSemi K) _ _ (fun i => ?_) _)
    show K.mul (cf K p i) (cf K q (k - i)) = K.mul (cf K p i) (cf K q (k + 1 - (i + 1)))
    rw [Nat.succ_sub_succ]

theorem demo_cf : cf LibInt.intR (mulP LibInt.intR [1, 2] [3, 4, 5]) 2 = 13 := by rfl

end LibCfMul

#print axioms LibCfMul.cf_addP
#print axioms LibCfMul.cf_mulP
#print axioms LibCfMul.demo_cf
