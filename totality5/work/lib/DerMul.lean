/-
  lib/DerMul.lean — T46 shared library: coefficients of the formal derivative (lib/PolyDer.der) and the
  product rule coefficientwise, over any commutative ring.
    cf_derA       cf (derA k p) j = (k + j) · p_j
    cf_der        cf (p') j = (j + 1) · p_(j+1)
    cf_der_mul    cf ((p q)') j = cf (p' q + p q') j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyDer
import lib.CfMul
import lib.Binom

namespace LibDerMul
open DetChain LibRing LibSum LibSemi LibPoly LibSylvRes LibPolyDer LibCfMul

theorem sub_self' : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => (Nat.succ_sub_succ n n).trans (sub_self' n)

variable {R : Type} (K : CRing R)

theorem cf_derA : ∀ (p : List R) (k j : Nat), cf K (derA K k p) j = K.mul (castN K (k + j)) (cf K p j)
  | [], _, _ => by show K.zero = K.mul _ K.zero; lib_ring
  | _ :: _, _, 0 => rfl
  | _ :: p, k, j + 1 => by
    show cf K (derA K (k + 1) p) j = _
    rw [cf_derA p (k + 1) j, show k + 1 + j = k + (j + 1) by lib_nat]
    rfl

theorem cf_der : ∀ (p : List R) (j : Nat), cf K (der K p) j = K.mul (castN K (j + 1)) (cf K p (j + 1))
  | [], _ => by show K.zero = K.mul _ K.zero; lib_ring
  | _ :: p, j => by
    show cf K (derA K 1 p) j = _
    rw [cf_derA, show 1 + j = j + 1 by lib_nat]
    rfl

/-- **Product rule, coefficientwise.** -/
theorem cf_der_mul (p q : List R) (j : Nat) :
    cf K (der K (mulP K p q)) j = cf K (addP K (mulP K (der K p) q) (mulP K p (der K q))) j := by
  rw [cf_der, cf_addP, cf_mulP, cf_mulP, cf_mulP]
  refine (mul_sum (toSemi K) (castN K (j + 1)) _ _).trans ?_
  -- split (j + 1) = i + (j + 1 − i)
  have hsplit : sum (toSemi K) (fun i => K.mul (castN K (j + 1)) (K.mul (cf K p i) (cf K q (j + 1 - i)))) (rng (j + 1 + 1))
      = K.add (sum (toSemi K) (fun i => K.mul (castN K i) (K.mul (cf K p i) (cf K q (j + 1 - i)))) (rng (j + 1 + 1)))
              (sum (toSemi K) (fun i => K.mul (castN K (j + 1 - i)) (K.mul (cf K p i) (cf K q (j + 1 - i)))) (rng (j + 1 + 1))) := by
    refine Eq.trans ?_ (sum_add (toSemi K) _ _ _)
    exact sum_ext_mem (toSemi K) _ _ _ (fun i hi => by
      obtain ⟨u, hu⟩ := Nat.le.dest (Nat.le_of_lt_succ (LibBinom.mem_rng hi))
      show K.mul (castN K (j + 1)) _ = K.add (K.mul (castN K i) _) (K.mul (castN K (j + 1 - i)) _)
      rw [← hu, LibSylvRes.add_sub_left', LibBinom.castN_add K i u]
      lib_ring)
  refine hsplit.trans ?_
  have hA : sum (toSemi K) (fun i => K.mul (castN K i) (K.mul (cf K p i) (cf K q (j + 1 - i)))) (rng (j + 1 + 1))
      = sum (toSemi K) (fun i => K.mul (cf K (der K p) i) (cf K q (j - i))) (rng (j + 1)) := by
    rw [LibResMulB.sum_first K _ (j + 1)]
    show K.add (K.mul K.zero _) _ = _
    have e : sum (toSemi K) (fun i => K.mul (castN K (i + 1)) (K.mul (cf K p (i + 1)) (cf K q (j + 1 - (i + 1))))) (rng (j + 1))
        = sum (toSemi K) (fun i => K.mul (cf K (der K p) i) (cf K q (j - i))) (rng (j + 1)) :=
      sum_ext (toSemi K) _ _ (fun i => by
        show K.mul (castN K (i + 1)) (K.mul (cf K p (i + 1)) (cf K q (j + 1 - (i + 1)))) = K.mul (cf K (der K p) i) (cf K q (j - i))
        rw [cf_der, Nat.succ_sub_succ]; lib_ring) _
    rw [e]; lib_ring
  have hB : sum (toSemi K) (fun i => K.mul (castN K (j + 1 - i)) (K.mul (cf K p i) (cf K q (j + 1 - i)))) (rng (j + 1 + 1))
      = sum (toSemi K) (fun i => K.mul (cf K p i) (cf K (der K q) (j - i))) (rng (j + 1)) := by
    rw [sum_rng_succ]
    have hz : j + 1 - (j + 1) = 0 := sub_self' (j + 1)
    show K.add _ (K.mul (castN K (j + 1 - (j + 1))) _) = _
    rw [hz]
    show K.add _ (K.mul K.zero _) = _
    have e : sum (toSemi K) (fun i => K.mul (castN K (j + 1 - i)) (K.mul (cf K p i) (cf K q (j + 1 - i)))) (rng (j + 1))
        = sum (toSemi K) (fun i => K.mul (cf K p i) (cf K (der K q) (j - i))) (rng (j + 1)) :=
      sum_ext_mem (toSemi K) _ _ _ (fun i hi => by
        obtain ⟨u, hu⟩ := Nat.le.dest (Nat.le_of_lt_succ (LibBinom.mem_rng hi))
        show K.mul (castN K (j + 1 - i)) (K.mul (cf K p i) (cf K q (j + 1 - i))) = K.mul (cf K p i) (cf K (der K q) (j - i))
        rw [cf_der, ← hu, show i + u + 1 = i + (u + 1) by lib_nat, LibSylvRes.add_sub_left', LibSylvRes.add_sub_left']
        lib_ring)
    rw [e]; lib_ring
  rw [hA, hB]

theorem demo_dm : der LibInt.intR (mulP LibInt.intR [1, 2] [3, 0, 1])
    = [6, 2, 6] := by rfl

end LibDerMul

#print axioms LibDerMul.sub_self'
#print axioms LibDerMul.cf_derA
#print axioms LibDerMul.cf_der
#print axioms LibDerMul.cf_der_mul
#print axioms LibDerMul.demo_dm
