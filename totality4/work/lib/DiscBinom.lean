/-
  lib/DiscBinom.lean — T46 shared library: the resultant of a binomial with its derivative (any commutative ring).
  For f = x^(m'+1) + c (coefficient list c :: 0^(m') ++ [1]):
    f' = (m' + 1) x^(m')  coefficientwise, and   Res_(m')(f, f') = (m' + 1)^(m'+1) · c^(m')
  (lib/SylvScal.res_scal_g and lib/ResXPow.res_xpow).  For x³ + 2 this is 108 (the discriminant is −108).
    cf_lgo0, cf_prodLin_zl    x^k as prodLin of k zeros
    der_binom                 the derivative
    res_binom                 the theorem
    demo_binom, 2, 3          x³ + 2: direct rfl, the instance of res_binom, and 3³·2² = 108
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DiscScal
import lib.ResXPow

namespace LibDiscBinom
open DetChain LibRing LibDet LibPoly LibDetPolyList LibSylvRes LibPolyDer LibDerMul LibSylvScal LibResCoprime LibResRoots
  LibResXPow

variable {R : Type} (K : CRing R)

theorem cf_lgo0 : ∀ (p : List R) (c : R) (j : Nat), cf K (lgo K K.zero p c) j = cf K (c :: p) j
  | [], _, _ => rfl
  | d :: p, c, 0 => by show K.add c (K.neg (K.mul K.zero d)) = c; lib_ring
  | d :: p, _, j + 1 => cf_lgo0 p d j

theorem cf_prodLin_zl : ∀ (k j : Nat), cf K (prodLin K (zl K k)) j = cf K (zeros K k ++ [K.one]) j
  | 0, _ => rfl
  | k + 1, j => by
    show cf K (lgo K K.zero (prodLin K (zl K k)) K.zero) j = cf K (K.zero :: (zeros K k ++ [K.one])) j
    rw [cf_lgo0]
    cases j with
    | zero => rfl
    | succ j => exact cf_prodLin_zl k j

theorem der_binom (m' : Nat) (c : R) :
    CEq K (der K (c :: (zeros K m' ++ [K.one]))) (mulC K (castN K (m' + 1)) (prodLin K (zl K m'))) := fun j => by
  rw [cf_der, cf_mulC, cf_prodLin_zl]
  show K.mul (castN K (j + 1)) (cf K (zeros K m' ++ [K.one]) j) = _
  rw [cf_zeros_single]
  cases Nat.decEq m' j with
  | isTrue h => rw [h]
  | isFalse h =>
    have hz : idM K m' j = K.zero := by
      show LibLegSum.indK (LibSum.toSemi K) (decide (m' = j)) = K.zero
      rw [decide_eq_false h]; rfl
    rw [hz]; lib_ring

/-- **Res(x^(m'+1) + c, (m'+1) x^(m')) = (m'+1)^(m'+1) c^(m').** -/
theorem res_binom (m' : Nat) (c : R) :
    det K (m' + (m' + 1)) (sylv K m' (c :: (zeros K m' ++ [K.one])) (der K (c :: (zeros K m' ++ [K.one]))))
      = K.mul (pw K (castN K (m' + 1)) (m' + 1)) (pw K c m') := by
  have hf : (c :: (zeros K m' ++ [K.one])).length = (m' + 1) + 1 := by
    show (zeros K m' ++ [K.one]).length + 1 = _
    rw [len_zeros_app]; rfl
  rw [det_ext K _ _ _ (fun i k _ _ => LibResRepeated.sylv_ceq K m' _ _ _ (der_binom K m' c) i k), res_scal_g,
    res_xpow K (m' + 1) _ hf m']
  rfl

theorem demo_binom : det LibInt.intR (2 + 3) (sylv LibInt.intR 2 [2, 0, 0, 1] (der LibInt.intR [2, 0, 0, 1])) = 108 := by rfl

theorem demo_binom2 : det LibInt.intR (2 + (2 + 1)) (sylv LibInt.intR 2 ((2 : Int) :: (zeros LibInt.intR 2 ++ [LibInt.intR.one]))
    (der LibInt.intR ((2 : Int) :: (zeros LibInt.intR 2 ++ [LibInt.intR.one]))))
    = LibInt.intR.mul (pw LibInt.intR (castN LibInt.intR (2 + 1)) (2 + 1)) (pw LibInt.intR 2 2) :=
  res_binom LibInt.intR 2 2

theorem demo_binom3 : LibInt.intR.mul (pw LibInt.intR (castN LibInt.intR (2 + 1)) (2 + 1)) (pw LibInt.intR 2 2) = 108 := by rfl

end LibDiscBinom

#print axioms LibDiscBinom.cf_lgo0
#print axioms LibDiscBinom.cf_prodLin_zl
#print axioms LibDiscBinom.der_binom
#print axioms LibDiscBinom.res_binom
#print axioms LibDiscBinom.demo_binom
#print axioms LibDiscBinom.demo_binom2
#print axioms LibDiscBinom.demo_binom3
