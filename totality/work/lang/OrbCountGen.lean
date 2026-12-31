/-
  lang/OrbCountGen — LGL Shimura step E11, the orbital count of 2 × 2 matrices for every prime p = 2 m + 3:
      #{M ∈ M_2(F_p) : tr M = t, det M = d} = p^2 + p χ(t^2 − 4 d)                                  (count_formula)
  A matrix of trace t is [[a, b], [c, t − a]]; its determinant is d exactly when b c = a (t − a) − d, so the count is
  mcount t d = Σ_a #{(b, c) : b c = a (t − a) − d}. By lang/OrbProdCnt.prod_count each fibre has (p − 1) + p [a (t − a) = d]
  elements, and #{a : a (t − a) = d} = 1 + χ(t^2 − 4 d) by lang/OrbRootCnt.root_count; so the count is
  p (p − 1) + p (1 + χ) = p^2 + p χ. This generalises the p = 3, 5, 7 checks of lang/OrbCount2 and lang/OrbCount7.
    mcount, delta_shift, sum_const, count_formula
  Lean 4 core plus lang/OrbProdCnt and lang/OrbRootCnt; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.OrbProdCnt
import lang.OrbRootCnt

namespace OrbCountGen

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- the number of matrices [[a, b], [c, t − a]] with determinant d. -/
def mcount (t d : Zp (2 * m + 1 + 1)) : Int :=
  sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => sumK LibInt.intR (fun c => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul b c) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg a))) ((ring (2 * m + 1 + 1)).neg d))) (L m)) (L m)) (L m)

/-- **[0 = x − d] = [x = d].** -/
theorem delta_shift (x d : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d)) = delta LibInt.intR x d :=
  OrbRootCnt.delta_iff m _ _ _ _
    (fun h => by
      have e : x = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d)) d := by lib_ring
      rw [e, ← h]
      lib_ring)
    (fun h => by
      rw [h]
      lib_ring)

/-- **a constant summed over F_p is p times the constant.** -/
theorem sum_const (c : Int) : sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => c) (L m) = c * ((2 * m + 1 + 1 + 1 : Nat) : Int) := by
  have h := mul_sumK LibInt.intR c (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (L m)
  have e : sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => c) (L m) = sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => LibInt.intR.mul c 1) (L m) :=
    sumK_ext LibInt.intR _ _ (fun _ => by show c = c * 1; lib_int) (L m)
  rw [e, ← h, OrbProdCnt.len_L m]
  rfl

/-- **#{M : tr M = t, det M = d} = p^2 + p χ(t^2 − 4 d).** -/
theorem count_formula (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d : Zp (2 * m + 1 + 1)) :
    mcount m t d = ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))) := by
  unfold mcount
  have e1 : ∀ a : Zp (2 * m + 1 + 1), sumK LibInt.intR (fun b => sumK LibInt.intR (fun c => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul b c) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg a))) ((ring (2 * m + 1 + 1)).neg d))) (L m)) (L m)
      = (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * delta LibInt.intR ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg a))) d := fun a => by
    rw [OrbProdCnt.prod_count m hpr, delta_shift m]
  rw [sumK_ext LibInt.intR _ _ e1 (L m)]
  have hs := sumK_add LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1)
    (fun a => ((2 * m + 1 + 1 + 1 : Nat) : Int) * delta LibInt.intR ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg a))) d) (L m)
  have hm := (mul_sumK LibInt.intR (((2 * m + 1 + 1 + 1 : Nat) : Int)) (fun a => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg a))) d) (L m)).symm
  have e2 : sumK LibInt.intR (fun a => (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * delta LibInt.intR ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg a))) d) (L m)
      = sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) (L m)
        + ((2 * m + 1 + 1 + 1 : Nat) : Int) * sumK LibInt.intR (fun a => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg a))) d) (L m) :=
    hs.trans (congrArg (fun x => sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) (L m) + x) hm)
  rw [e2, sum_const m, OrbRootCnt.root_count m hpr t d]
  lib_int

end OrbCountGen

#print axioms OrbCountGen.mcount
#print axioms OrbCountGen.delta_shift
#print axioms OrbCountGen.sum_const
#print axioms OrbCountGen.count_formula
