/-
  lib/ResRepeated.lean — T46 shared library: a repeated factor kills Res(f, f') (any commutative ring).
  For h monic of degree p + 1 and q monic of degree r + 1, f = h (h q):
    f' = h · (h' q + (h q)')  coefficientwise (lib/DerMul), so f and f' share the factor h and
    Res_n(f, f') = 0 with n = deg f − 1 (lib/ResCommonZero).
    sylv_ceq       the Sylvester matrix only reads coefficients of g
    len_mulP_eq    |p q| = |p| + |q| − 1 for nonempty lists
    der_repeated   f' = h · B coefficientwise
    res_repeated   the theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResCommonZero
import lib.CfRing
import lib.ResCoprime

namespace LibResRepeated
open DetChain LibRing LibDet LibPoly LibDetPolyList LibSylvRes LibCfMul LibPolyDer LibDerMul LibCfRing LibResCoprime

variable {R : Type} (K : CRing R)

theorem sylv_ceq (n : Nat) (f g g' : List R) (h : CEq K g g') (i k : Nat) : sylv K n f g i k = sylv K n f g' i k := by
  show cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) k = cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g')) k
  cases Nat.blt i n with
  | true => rfl
  | false => exact LibResTop.cf_zeros_congr K g g' h (i - n) k

theorem len_mulP_eq (a b : Nat) (p q : List R) (hp : p.length = a + 1) (hq : q.length = b + 1) :
    (mulP K p q).length = a + b + 1 := by
  cases p with
  | nil => exact absurd hp (fun h => nomatch h)
  | cons c p =>
    rw [LibResMulG.len_mulP K b q hq c p, show p.length = a from Nat.succ.inj hp]; lib_nat

/-- **(h (h q))' = h · (h' q + (h q)')** coefficientwise. -/
theorem der_repeated (h q : List R) :
    CEq K (der K (mulP K h (mulP K h q))) (mulP K h (addP K (mulP K (der K h) q) (der K (mulP K h q)))) := fun T => by
  rw [cf_der_mul, cf_addP, cf_mulP_addP_r, ← cf_mulP_assoc K h (der K h) q, comm K h (der K h) |> fun e =>
    cf_mulP_congr K (mulP K h (der K h)) (mulP K (der K h) h) q q e (fun _ => rfl), cf_mulP_assoc]

/-- **A repeated factor kills the discriminant:** Res_n(h² q, (h² q)') = 0, n = deg f − 1. -/
theorem res_repeated (p r : Nat) (h q : List R) (hh : h.length = p + 2) (hm : cf K h (p + 1) = K.one)
    (hq : q.length = r + 2) (hqm : cf K q (r + 1) = K.one) :
    det K ((p + p + r + 2) + (p + (p + r + 1) + 1 + 1))
      (sylv K (p + p + r + 2) (mulP K h (mulP K h q)) (der K (mulP K h (mulP K h q)))) = K.zero := by
  have ha := LibResMulFirstAll.monic_mul K p r h q hh hq hm hqm
  have hd1 : (mulP K (der K h) q).length = p + r + 1 + 1 :=
    (len_mulP_eq K p (r + 1) (der K h) q (len_der K p h hh) hq).trans (by lib_nat)
  have hd2 : (der K (mulP K h q)).length = p + r + 1 + 1 := len_der K (p + r + 1) _ ha.1
  have hB : (addP K (mulP K (der K h) q) (der K (mulP K h q))).length = p + r + 1 + 1 := by
    rw [LibResMulG.len_addP_ge K _ _ (by rw [hd1, hd2]; exact Nat.le_refl _), hd1]
  have e := LibResCommonZero.res_common_zero K (p + p + r + 2) p (p + r + 1) (p + r + 1) h (mulP K h q)
    (addP K (mulP K (der K h) q) (der K (mulP K h q))) hh hm ha.1 ha.2 hB (Nat.le_of_eq (by lib_nat))
  refine Eq.trans ?_ e
  exact det_ext K _ _ _ (fun i k _ _ => sylv_ceq K _ _ _ _ (der_repeated K h q) i k)

theorem demo_rep : det LibInt.intR (3 + 4) (sylv LibInt.intR 3 (mulP LibInt.intR [1, 1] (mulP LibInt.intR [1, 1] [-2, 0, 1]))
    (der LibInt.intR (mulP LibInt.intR [1, 1] (mulP LibInt.intR [1, 1] [-2, 0, 1])))) = 0 := by
  rfl

end LibResRepeated

#print axioms LibResRepeated.sylv_ceq
#print axioms LibResRepeated.len_mulP_eq
#print axioms LibResRepeated.der_repeated
#print axioms LibResRepeated.res_repeated
#print axioms LibResRepeated.demo_rep
