/-
  lib/CompDer.lean — T46 shared library: the chain rule for polynomial composition, coefficientwise,
  over any commutative ring:
    der_single   (c)' ≡ 0
    der_mulP     (p q)' ≡ p' q + p q'
    compP_der    (f ∘ q)' ≡ (f' ∘ q) · q'
    demo_chain   integer check: ((x^2 + 1) ∘ (x^2 + x))' at the list level
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CompLaws
import lib.DerTaylor

namespace LibCompDer
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyComp LibCompLaws
  LibPolyDer LibDerMul LibDerTaylor

variable {R : Type} (K : CRing R)

theorem der_single (c : R) : CEq K (der K [c]) [] := fun j => by
  rw [cf_der]; show K.mul _ K.zero = K.zero; lib_ring

theorem der_mulP (p q : List R) : CEq K (der K (mulP K p q)) (addP K (mulP K (der K p) q) (mulP K p (der K q))) :=
  fun j => cf_der_mul K p q j

theorem cf_nil (j : Nat) : cf K ([] : List R) j = K.zero := rfl

theorem cf_mulP_nil_l (q : List R) (j : Nat) : cf K (mulP K [] q) j = K.zero := by
  rw [LibResMulFirstAll.cf_mulP_comm]; exact cf_mulP_zero_r K q [] (cf_nil K) j

/-- **Chain rule.** `(f ∘ q)' ≡ (f' ∘ q) · q'`. -/
theorem compP_der (q : List R) : ∀ f : List R, CEq K (der K (compP K q f)) (mulP K (compP K q (der K f)) (der K q))
  | [] => fun j => by
    show cf K (der K []) j = cf K (mulP K [] (der K q)) j
    rw [cf_mulP_nil_l]; rfl
  | c :: p => fun j => by
    have ih := compP_der q p
    -- left side
    show cf K (der K (addP K [c] (mulP K q (compP K q p)))) j = _
    rw [der_addP K [c] _ j, cf_addP, der_single K c j, cf_nil, der_mulP K q _ j, cf_addP,
      cf_mulP_congr K q q _ _ (fun _ => rfl) ih j, ← cf_mulP_assoc]
    -- right side
    rw [cf_mulP_congr K _ (addP K (compP K q p) (compP K q (K.zero :: der K p))) (der K q) (der K q)
        (fun i => (compP_ceq K q _ _ (der_cons K c p) i).trans (compP_add K q p _ i)) (fun _ => rfl) j,
      cf_mulP_addP_l]
    show _ = K.add _ (cf K (mulP K (addP K [K.zero] (mulP K q (compP K q (der K p)))) (der K q)) j)
    rw [cf_mulP_addP_l, cf_mulP_congr K [K.zero] [] (der K q) (der K q) (cf_single0 K) (fun _ => rfl) j,
      cf_mulP_nil_l, LibResMulFirstAll.cf_mulP_comm K (der K q) (compP K q p)]
    lib_ring

theorem demo_chain :
    der LibInt.intR (compP LibInt.intR [0, 1, 1] [1, 0, 1]) = [0, 2, 6, 4, 0, 0] := by decide

theorem demo_chain2 :
    mulP LibInt.intR (compP LibInt.intR [0, 1, 1] (der LibInt.intR [1, 0, 1])) (der LibInt.intR [0, 1, 1]) = [0, 2, 6, 4, 0, 0] := by
  decide

end LibCompDer

#print axioms LibCompDer.der_single
#print axioms LibCompDer.der_mulP
#print axioms LibCompDer.cf_nil
#print axioms LibCompDer.cf_mulP_nil_l
#print axioms LibCompDer.compP_der
#print axioms LibCompDer.demo_chain
#print axioms LibCompDer.demo_chain2
