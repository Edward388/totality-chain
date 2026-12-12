/-
  lib/DiscMulGen.lean — T46 shared library: the discriminant of a product without splitting.
  For f1, f2 monic of degrees p1 + 1, p2 + 1 over any commutative ring, with F = f1 f2 and n = deg F − 1:
    Res_n(F, F') = (−1)^((p1+1)(p2+1)) · Res(f1, f1') · Res(f2, f2') · Res(f1, f2)².
  Route: lib/ResMulFirstAll splits the first argument; F' = f1' f2 + f1 f2' (lib/DerMul) and lib/ResTop.res_mod
  drops the multiple of f_i; lib/ResMulGen splits the second argument; lib/ResSwap swaps Res(f2, f1).
    res_der_f1     Res_n(f1, F') = Res(f1, f1') Res(f1, f2)
    res_der_f2     Res_n(f2, F') = Res(f2, f1) Res(f2, f2')
    disc_mul_gen   the theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResMulFirstAll
import lib.DerMul

namespace LibDiscMulGen
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResSwap LibResTop LibCfMul LibPolyDer
  LibDerMul LibResMulFirstAll

variable {R : Type} (K : CRing R)

theorem len_mul_le (a b : Nat) (p q : List R) (hp : p.length = a + 1) (hq : q.length = b + 1) :
    (mulP K p q).length ≤ a + b + 1 := by
  cases p with
  | nil => exact absurd hp (fun h => nomatch h)
  | cons c p =>
    rw [LibResMulG.len_mulP K b q hq c p, show p.length = a from Nat.succ.inj hp]
    exact Nat.le_of_eq (by lib_nat)

theorem res_der_f1 (p1 p2 : Nat) (f1 f2 : List R) (hf1 : f1.length = p1 + 2) (hf2 : f2.length = p2 + 2)
    (hm1 : cf K f1 (p1 + 1) = K.one) :
    det K ((p1 + p2 + 1) + (p1 + 1)) (sylv K (p1 + p2 + 1) f1 (der K (mulP K f1 f2)))
      = K.mul (det K (p1 + (p1 + 1)) (sylv K p1 f1 (der K f1))) (det K ((p2 + 1) + (p1 + 1)) (sylv K (p2 + 1) f1 f2)) := by
  have hd1 : (der K f1).length = p1 + 1 := len_der K p1 f1 hf1
  have hd2 : (der K f2).length = p2 + 1 := len_der K p2 f2 hf2
  have hz : ∀ j, p1 + p2 + 1 + 1 ≤ j → cf K (mulP K (der K f1) f2) j = K.zero := fun j hj =>
    cf_ge K _ j (Nat.le_trans (len_mul_le K p1 (p2 + 1) _ _ hd1 hf2) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hj))
  have hg' : ∀ j, cf K (der K (mulP K f1 f2)) j
      = K.add (cf K (mulP K (der K f1) f2) j)
          (sum (toSemi K) (fun k => K.mul (cf K (der K f2) k) (cf K (zeros K k ++ f1) j)) (rng (p2 + 1))) := fun j => by
    rw [cf_der_mul, cf_addP, cf_mulP_comm K f1 (der K f2), cf_mulP_zs K f1 (der K f2), hd2]
  have e := res_mod K (p1 + p2 + 1) 0 (p1 + 1) (p2 + 1) f1 (mulP K (der K f1) f2) (der K (mulP K f1 f2)) _ hf1 hm1 hz
    (Nat.le_of_eq (by lib_nat)) hg'
  have hmul := LibResMulGen.res_mul_gen K p1 (p2 + 1) p1 f1 (der K f1) f2 hf1 hm1 hd1 hf2
  refine e.trans ?_
  show K.mul K.one _ = _
  rw [show p1 + p2 + 1 = p1 + (p2 + 1) from rfl, hmul]
  lib_ring

theorem res_der_f2 (p1 p2 : Nat) (f1 f2 : List R) (hf1 : f1.length = p1 + 2) (hf2 : f2.length = p2 + 2)
    (hm2 : cf K f2 (p2 + 1) = K.one) :
    det K ((p1 + p2 + 1) + (p2 + 1)) (sylv K (p1 + p2 + 1) f2 (der K (mulP K f1 f2)))
      = K.mul (det K ((p1 + 1) + (p2 + 1)) (sylv K (p1 + 1) f2 f1)) (det K (p2 + (p2 + 1)) (sylv K p2 f2 (der K f2))) := by
  have hd1 : (der K f1).length = p1 + 1 := len_der K p1 f1 hf1
  have hd2 : (der K f2).length = p2 + 1 := len_der K p2 f2 hf2
  have hz : ∀ j, p1 + p2 + 1 + 1 ≤ j → cf K (mulP K f1 (der K f2)) j = K.zero := fun j hj =>
    cf_ge K _ j (Nat.le_trans (len_mul_le K (p1 + 1) p2 _ _ hf1 hd2) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hj))
  have hg' : ∀ j, cf K (der K (mulP K f1 f2)) j
      = K.add (cf K (mulP K f1 (der K f2)) j)
          (sum (toSemi K) (fun k => K.mul (cf K (der K f1) k) (cf K (zeros K k ++ f2) j)) (rng (p1 + 1))) := fun j => by
    rw [cf_der_mul, cf_addP, cf_mulP_zs K f2 (der K f1), hd1]
    exact K.add_comm _ _
  have e := res_mod K (p1 + p2 + 1) 0 (p2 + 1) (p1 + 1) f2 (mulP K f1 (der K f2)) (der K (mulP K f1 f2)) _ hf2 hm2 hz
    (Nat.le_of_eq (by lib_nat)) hg'
  have hmul := LibResMulGen.res_mul_gen K (p1 + 1) p2 p2 f2 f1 (der K f2) hf2 hm2 hf1 hd2
  rw [show p1 + 1 + p2 = p1 + p2 + 1 by lib_nat] at hmul
  refine e.trans ?_
  show K.mul K.one _ = _
  rw [hmul]
  lib_ring

/-- **disc(f1 f2) = ± disc f1 · disc f2 · Res(f1, f2)²** (as resultants with the derivative), f1, f2 monic. -/
theorem disc_mul_gen (p1 p2 : Nat) (f1 f2 : List R) (hf1 : f1.length = p1 + 2) (hf2 : f2.length = p2 + 2)
    (hm1 : cf K f1 (p1 + 1) = K.one) (hm2 : cf K f2 (p2 + 1) = K.one) :
    det K ((p1 + p2 + 1) + (p1 + p2 + 1 + 1)) (sylv K (p1 + p2 + 1) (mulP K f1 f2) (der K (mulP K f1 f2)))
      = K.mul (sg K ((p1 + 1) * (p2 + 1)))
          (K.mul (K.mul (det K (p1 + (p1 + 1)) (sylv K p1 f1 (der K f1))) (det K (p2 + (p2 + 1)) (sylv K p2 f2 (der K f2))))
            (K.mul (det K ((p2 + 1) + (p1 + 1)) (sylv K (p2 + 1) f1 f2)) (det K ((p2 + 1) + (p1 + 1)) (sylv K (p2 + 1) f1 f2)))) := by
  have hF := monic_mul K p1 p2 f1 f2 hf1 hf2 hm1 hm2
  have hdF : (der K (mulP K f1 f2)).length = p1 + p2 + 1 + 1 := len_der K (p1 + p2 + 1) _ hF.1
  rw [res_mul_first_all K (p1 + p2 + 1) p1 p2 f1 f2 _ hf1 hf2 hm1 hm2 (Nat.le_of_eq hdF),
    res_der_f1 K p1 p2 f1 f2 hf1 hf2 hm1, res_der_f2 K p1 p2 f1 f2 hf1 hf2 hm2, res_swap K (p2 + 1) p1 f1 f2]
  lib_ring

theorem demo_dmg : det LibInt.intR (2 + 3) (sylv LibInt.intR 2 (mulP LibInt.intR [-2, 0, 1] [1, 1]) (der LibInt.intR (mulP LibInt.intR [-2, 0, 1] [1, 1])))
    = (det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [-2, 0, 1] (der LibInt.intR [-2, 0, 1])) * det LibInt.intR (0 + 1) (sylv LibInt.intR 0 [1, 1] (der LibInt.intR [1, 1]))
        * (det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [-2, 0, 1] [1, 1]) * det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [-2, 0, 1] [1, 1]))) := by
  rfl

end LibDiscMulGen

#print axioms LibDiscMulGen.len_mul_le
#print axioms LibDiscMulGen.res_der_f1
#print axioms LibDiscMulGen.res_der_f2
#print axioms LibDiscMulGen.disc_mul_gen
#print axioms LibDiscMulGen.demo_dmg
