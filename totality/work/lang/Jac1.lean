/-
  lang/Jac1 — T48, cycle 726: **the Jacobsthal family T(c) = Σ_x χ(x⁵ + cx) is χ-equivariant on 4th-power classes** (OPEN 256a-split, J1):
    tw_pt    (ux)⁵ + (c u⁴)(ux) = u⁵ (x⁵ + cx)
    tw_cls   u ≠ 0 ⇒ T(c u⁴) = χ(u) T(c)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Genus2

namespace Jac1

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount

variable (m : Nat)

def T (c : Zp (2 * m + 1 + 1)) : Int :=
  sumK LibInt.intR (fun x => chi m ((K m).add ((K m).mul ((K m).mul ((K m).mul ((K m).mul x x) x) x) x) ((K m).mul c x))) (ConicSum.L m)

theorem tw_pt (u c x : Zp (2 * m + 1 + 1)) :
    (K m).add ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).mul u x) ((K m).mul u x)) ((K m).mul u x)) ((K m).mul u x)) ((K m).mul u x))
        ((K m).mul ((K m).mul c ((K m).mul ((K m).mul u u) ((K m).mul u u))) ((K m).mul u x))
      = (K m).mul ((K m).mul ((K m).mul u u) ((K m).mul u u)) ((K m).mul u ((K m).add ((K m).mul ((K m).mul ((K m).mul ((K m).mul x x) x) x) x) ((K m).mul c x))) := by
  lib_ring

/-- **T(c u⁴) = χ(u) T(c).** -/
theorem tw_cls (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (u c : Zp (2 * m + 1 + 1)) (hu : u ≠ (K m).zero) :
    T m ((K m).mul c ((K m).mul ((K m).mul u u) ((K m).mul u u))) = chi m u * T m c := by
  have huu : (K m).mul u u ≠ (K m).zero := fun e => by
    rcases G4Gen.mul_eq_zero m hpr u u e with e1 | e1 <;> exact hu e1
  unfold T
  have hsc : ∀ G : Zp (2 * m + 1 + 1) → Int, sumK LibInt.intR (fun x => G ((K m).mul u x)) (ConicSum.L m) = sumK LibInt.intR G (ConicSum.L m) :=
    fun G => CharSumGen.sum_scale LibInt.intR (2 * m) hpr G u hu
  rw [← hsc]
  show _ = LibInt.intR.mul _ _
  rw [mul_sumK]
  exact sumK_ext LibInt.intR _ _ (fun x => by
    show chi m (_) = _
    rw [tw_pt m u c x, Genus2.chi_sq_mul m hpr _ _ huu, chi_mul m hpr]; rfl) _

end Jac1

#print axioms Jac1.T
#print axioms Jac1.tw_pt
#print axioms Jac1.tw_cls
