/-
  lang/OrbNormCnt — LGL Shimura step E11 (the zeros of the norm form of R[C] over F_p). For every prime p = 2 m + 3 and
  N(x, z) = x^2 + t x z + d z^2 = det (x I + z C) (lang/OrbCentNorm):
      z ≠ 0:  #{x : N(x, z) = 0} = 1 + χ(t^2 − 4 d)            (x = −z b, N = z^2 (d − b (t − b)); inner_nz)
      z = 0:  #{x : N(x, 0) = 0} = #{x : x^2 = 0} = 1                                          (inner_z)
      #{(x, z) : N(x, z) = 0} = 1 + (p − 1)(1 + χ(t^2 − 4 d))                                   (zero_count)
  so the unit group of the centraliser F_p[C] has p^2 − 1 − (p − 1)(1 + χ) = (p − 1)(p − χ(t^2 − 4 d)) elements:
  (p − 1)^2 for a split class, p^2 − 1 for a non-split class.
    fac, inner_nz, inner_z, inner_pt, zero_count
  Lean 4 core plus lang/OrbRootCnt, lang/OrbCountGen; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.OrbRootCnt
import lang.OrbCountGen

namespace OrbNormCnt

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

theorem fac (t d z b : Zp (2 * m + 1 + 1)) : ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg b)) ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg b))) ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg b)) z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul z z))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul z z) ((ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg b))))) := by
  lib_ring

/-- **for z ≠ 0: #{x : N(x, z) = 0} = 1 + χ(t^2 − 4 d).** -/
theorem inner_nz (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d z : Zp (2 * m + 1 + 1)) (hz : z ≠ (ring (2 * m + 1 + 1)).zero) :
    sumK LibInt.intR (fun x => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul x z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul z z))) (ring (2 * m + 1 + 1)).zero) (L m) = 1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))) := by
  have hiv : (ring (2 * m + 1 + 1)).mul (iv m z) z = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr z hz
  have hst : ∀ b : Zp (2 * m + 1 + 1), ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m z) ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg b)))) = b := fun b => by
    have e : ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m z) ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg b)))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m z) z) b := by lib_ring
    rw [e, hiv]
    lib_ring
  have hts : ∀ x : Zp (2 * m + 1 + 1), ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m z) x)))) = x := fun x => by
    have e : ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m z) x)))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m z) z) x := by lib_ring
    rw [e, hiv]
    lib_ring
  have hre := reindex LibInt.intR (L m) (CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR)
    (fun b => ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg b))) (fun x => ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (iv m z) x))) hst hts (fun x => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul x z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul z z))) (ring (2 * m + 1 + 1)).zero)
  rw [← hre]
  have pt : ∀ b : Zp (2 * m + 1 + 1), delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg b)) ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg b))) ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).neg b)) z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul z z))) (ring (2 * m + 1 + 1)).zero = delta LibInt.intR ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg b))) d := fun b =>
    OrbRootCnt.delta_iff m _ _ _ _
      (fun h => by
        rw [fac m t d z b] at h
        have e : (ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg b)))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m z) (iv m z)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul z z) ((ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg b)))))) := by
          have e1 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m z) (iv m z)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul z z) ((ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg b))))))
              = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m z) z) ((ring (2 * m + 1 + 1)).mul (iv m z) z)) ((ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg b))))) := by lib_ring
          rw [e1, hiv]
          lib_ring
        rw [h] at e
        have e2 : ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg b))) = (ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg b)))))) := by lib_ring
        rw [e2, e]
        lib_ring)
      (fun h => by
        rw [fac m t d z b, h]
        lib_ring)
  rw [sumK_ext LibInt.intR _ _ pt (L m)]
  exact OrbRootCnt.root_count m hpr t d

/-- **#{x : N(x, 0) = 0} = 1.** -/
theorem inner_z (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun x => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul x (ring (2 * m + 1 + 1)).zero))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero))) (ring (2 * m + 1 + 1)).zero) (L m) = 1 := by
  have pt : ∀ x : Zp (2 * m + 1 + 1), delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul x (ring (2 * m + 1 + 1)).zero))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero))) (ring (2 * m + 1 + 1)).zero = delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) (ring (2 * m + 1 + 1)).zero := fun x =>
    congrArg (fun y => delta LibInt.intR y (ring (2 * m + 1 + 1)).zero) (by lib_ring)
  rw [sumK_ext LibInt.intR _ _ pt (L m)]
  have h := SqCount.sq_count m hpr (ring (2 * m + 1 + 1)).zero
  rw [chi_zero m] at h
  exact h.trans (by lib_int)

/-- **#{x : N(x, z) = 0} = (1 + χ) − χ [z = 0].** -/
theorem inner_pt (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d z : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun x => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul x z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul z z))) (ring (2 * m + 1 + 1)).zero) (L m)
      = (1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) + delta LibInt.intR z (ring (2 * m + 1 + 1)).zero * ((-1) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) := by
  by_cases hz : z = (ring (2 * m + 1 + 1)).zero
  · rw [hz, OrbProdCnt.delta_self m, inner_z m hpr t d]
    lib_int
  · rw [OrbProdCnt.delta_ne m z _ hz, inner_nz m hpr t d z hz]
    lib_int

/-- **#{(x, z) : N(x, z) = 0} = 1 + (p − 1)(1 + χ(t^2 − 4 d)).** -/
theorem zero_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun z => sumK LibInt.intR (fun x => delta LibInt.intR ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).mul x z))) ((ring (2 * m + 1 + 1)).mul d ((ring (2 * m + 1 + 1)).mul z z))) (ring (2 * m + 1 + 1)).zero) (L m)) (L m)
      = 1 + (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) * (1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) := by
  rw [sumK_ext LibInt.intR _ _ (fun z => inner_pt m hpr t d z) (L m)]
  have hs := sumK_add LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => 1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (fun z => delta LibInt.intR z (ring (2 * m + 1 + 1)).zero * ((-1) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))))) (L m)
  have hp := sumK_ext LibInt.intR (fun z => delta LibInt.intR z (ring (2 * m + 1 + 1)).zero * ((-1) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))))) (fun z => ((-1) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) * delta LibInt.intR z (ring (2 * m + 1 + 1)).zero)
    (fun z => LibInt.intR.mul_comm _ _) (L m)
  have hm := (mul_sumK LibInt.intR ((-1) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (fun z => delta LibInt.intR z (ring (2 * m + 1 + 1)).zero) (L m)).symm
  have hc : sumK LibInt.intR (fun z => delta LibInt.intR z (ring (2 * m + 1 + 1)).zero) (L m) = 1 := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero
  have e : sumK LibInt.intR (fun z => (1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) + delta LibInt.intR z (ring (2 * m + 1 + 1)).zero * ((-1) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))))) (L m)
      = sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => 1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m) + ((-1) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) * sumK LibInt.intR (fun z => delta LibInt.intR z (ring (2 * m + 1 + 1)).zero) (L m) :=
    hs.trans (congrArg (fun y => sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => 1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m) + y) (hp.trans hm))
  rw [e, OrbCountGen.sum_const m, hc]
  lib_int

end OrbNormCnt

#print axioms OrbNormCnt.fac
#print axioms OrbNormCnt.inner_nz
#print axioms OrbNormCnt.inner_z
#print axioms OrbNormCnt.inner_pt
#print axioms OrbNormCnt.zero_count
