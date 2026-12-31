/-
  lang/OrbCountSum — LGL Shimura step E11, a consistency check of the orbital count: summing
  #{M : tr M = t, det M = d} = p^2 + p χ(t^2 − 4 d) (lang/OrbCountGen) over all d gives p^3, the number of 2 × 2
  matrices with trace t, because d ↦ t^2 − 4 d is a bijection of F_p (4 is invertible) and Σ χ = 0 (lang/QChar.chi_sum).
    four_inv, aff_l, aff_r, chi_aff, count_sum
  Lean 4 core plus lang/OrbCountGen; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.OrbCountGen

namespace OrbCountSum

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- **4 is invertible mod p, with inverse (1/2)^2.** -/
theorem four_inv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).one := by
  have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))
      = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) := by lib_ring
  rw [e, OrbRootCnt.two_inv m hpr]
  lib_ring

theorem aff_l (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d : Zp (2 * m + 1 + 1)) : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))))) = d := by
  have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) d := by lib_ring
  rw [e, four_inv m hpr]
  lib_ring

theorem aff_r (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t y : Zp (2 * m + 1 + 1)) : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg y))))) = y := by
  have e : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg y)))))
      = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg y)))) := by lib_ring
  rw [e, four_inv m hpr]
  lib_ring

/-- **Σ_d χ(t^2 − 4 d) = 0.** -/
theorem chi_aff (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1)) : sumK LibInt.intR (fun d => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m) = 0 :=
  (reindex LibInt.intR (L m) (CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR)
    (fun d => (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))) (fun y => (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg y))) (fun d => aff_l m hpr t d) (fun y => aff_r m hpr t y) (chi m)).trans
    (chi_sum m hpr)

/-- **Σ_d #{M : tr M = t, det M = d} = p^3.** -/
theorem count_sum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun d => OrbCountGen.mcount m t d) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) := by
  rw [sumK_ext LibInt.intR _ _ (fun d => OrbCountGen.count_formula m hpr t d) (L m)]
  have hs := sumK_add LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int)) (fun d => ((2 * m + 1 + 1 + 1 : Nat) : Int) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m)
  have hm := (mul_sumK LibInt.intR (((2 * m + 1 + 1 + 1 : Nat) : Int)) (fun d => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m)).symm
  have e2 : sumK LibInt.intR (fun d => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m)
      = sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int)) (L m) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * sumK LibInt.intR (fun d => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))) (L m) :=
    hs.trans (congrArg (fun x => sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int)) (L m) + x) hm)
  rw [e2, OrbCountGen.sum_const m, chi_aff m hpr t]
  lib_int

end OrbCountSum

#print axioms OrbCountSum.four_inv
#print axioms OrbCountSum.aff_l
#print axioms OrbCountSum.aff_r
#print axioms OrbCountSum.chi_aff
#print axioms OrbCountSum.count_sum
