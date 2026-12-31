/-
  lang/OrbSingCnt — LGL Shimura step E11: the singular matrices. For every prime p = 2 m + 3:
      Σ_x χ(x^2) = p − 1                                   (chi_sq_sum: χ(x^2) = 1 for x ≠ 0, χ(0) = 0)
      Σ_t #{M : tr M = t, det M = 0} = p^3 + p^2 − p        (sing_count, from lang/OrbCountGen)
  and with lang/OrbDetCnt ((p − 1)(p^3 − p) invertible matrices): (p − 1)(p^3 − p) + (p^3 + p^2 − p) = p^4 (total)
  and p^4 − (p^3 + p^2 − p) = (p^2 − 1)(p^2 − p) = |GL_2(F_p)| (gl_order).
    chi_sq_pt, chi_sq_sum, sing_count, total, gl_order
  Lean 4 core plus lang/OrbDetCnt; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.OrbDetCnt

namespace OrbSingCnt

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

theorem chi_sq_pt (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) : chi m ((ring (2 * m + 1 + 1)).mul x x) = 1 + (-1) * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero := by
  by_cases hx : x = (ring (2 * m + 1 + 1)).zero
  · rw [hx, DetChain.zero_mul', chi_zero m, OrbProdCnt.delta_self m]
    rfl
  · rw [chi_sq m hpr x hx, OrbProdCnt.delta_ne m x _ hx]
    rfl

/-- **Σ_x χ(x^2) = p − 1.** -/
theorem chi_sq_sum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).mul x x)) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1 := by
  rw [sumK_ext LibInt.intR _ _ (fun x => chi_sq_pt m hpr x) (L m)]
  have hs := sumK_add LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (fun x => (-1) * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m)
  have hm := (mul_sumK LibInt.intR (-1) (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m)).symm
  have e2 : sumK LibInt.intR (fun x => 1 + (-1) * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m)
      = sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (L m) + (-1) * sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m) :=
    hs.trans (congrArg (fun y => sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (L m) + y) hm)
  have hc : sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m) = 1 :=
    CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero
  rw [e2, OrbProdCnt.len_L m, hc]
  lib_int

/-- **#{M : det M = 0} = p^3 + p^2 − p.** -/
theorem sing_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun t => OrbCountGen.mcount m t (ring (2 * m + 1 + 1)).zero) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - ((2 * m + 1 + 1 + 1 : Nat) : Int) := by
  have pt : ∀ t : Zp (2 * m + 1 + 1), OrbCountGen.mcount m t (ring (2 * m + 1 + 1)).zero = ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * chi m ((ring (2 * m + 1 + 1)).mul t t) := fun t => by
    rw [OrbCountGen.count_formula m hpr t (ring (2 * m + 1 + 1)).zero]
    have e : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).zero)) = (ring (2 * m + 1 + 1)).mul t t := by lib_ring
    rw [e]
  rw [sumK_ext LibInt.intR _ _ pt (L m)]
  have hs := sumK_add LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int)) (fun t => ((2 * m + 1 + 1 + 1 : Nat) : Int) * chi m ((ring (2 * m + 1 + 1)).mul t t)) (L m)
  have hm := (mul_sumK LibInt.intR (((2 * m + 1 + 1 + 1 : Nat) : Int)) (fun t => chi m ((ring (2 * m + 1 + 1)).mul t t)) (L m)).symm
  have e2 : sumK LibInt.intR (fun t => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * chi m ((ring (2 * m + 1 + 1)).mul t t)) (L m)
      = sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int)) (L m) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * sumK LibInt.intR (fun t => chi m ((ring (2 * m + 1 + 1)).mul t t)) (L m) :=
    hs.trans (congrArg (fun y => sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int)) (L m) + y) hm)
  rw [e2, OrbCountGen.sum_const m, chi_sq_sum m hpr]
  lib_int

/-- **(p − 1)(p^3 − p) + (p^3 + p^2 − p) = p^4: every matrix is counted once.** -/
theorem total (p : Int) : (p - 1) * (p * p * p - p) + (p * p * p + p * p - p) = p * p * p * p := by
  lib_int

/-- **p^4 − #{det = 0} = |GL_2(F_p)| = (p^2 − 1)(p^2 − p).** -/
theorem gl_order (p : Int) : p * p * p * p - (p * p * p + p * p - p) = (p * p - 1) * (p * p - p) := by
  lib_int

end OrbSingCnt

#print axioms OrbSingCnt.chi_sq_pt
#print axioms OrbSingCnt.chi_sq_sum
#print axioms OrbSingCnt.sing_count
#print axioms OrbSingCnt.total
#print axioms OrbSingCnt.gl_order
