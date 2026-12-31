/-
  lang/LegendreY2Count — LGL Shimura step E10 (point count of the simplest Shimura curve): the Legendre parameters of
  smooth curves with full level-2 structure over F_p, for every prime p = 2 m + 3:
      #{λ ∈ F_p : λ ≠ 0, λ ≠ 1} = p − 2                                                         (y2_count)
  Every curve with full level-2 structure has a Legendre model y^2 = x(x − 1)(x − λ) up to a quadratic twist
  (lang/LegendreNormal, lang/LegendreTwist), smooth exactly when λ(λ − 1) is invertible (lang/LegendreSmooth), and an
  isomorphism respecting the level-2 structure forces λ = μ (lang/LegendreRigid); so these p − 2 parameters are the
  points of Y(2) = P^1 − {0, 1, ∞}, and adding the three cusps gives p + 1 = #P^1(F_p) (x2_count).
    y2_count, x2_count
  Lean 4 core plus lang/OrbCountGen (counting tools); proofs by hand (lib_int), no axioms.
-/
import lang.OrbCountGen

namespace LegendreY2Count

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- **#{λ : λ ≠ 0, 1} = p − 2.** -/
theorem y2_count :
    sumK LibInt.intR (fun l => (1 : Int) + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) (L m)
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) - 2 := by
  have hc0 : sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero) (L m) = 1 :=
    CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero
  have hc1 : sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one) (L m) = 1 :=
    CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).one
  have hs1 := sumK_add LibInt.intR (fun l => (1 : Int) + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero)
    (fun l => (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) (L m)
  have hs2 := sumK_add LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (fun l => (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero) (L m)
  have hm0 := (mul_sumK LibInt.intR (-1) (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero) (L m)).symm
  have hm1 := (mul_sumK LibInt.intR (-1) (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one) (L m)).symm
  have eA : sumK LibInt.intR (fun l => (1 : Int) + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero) (L m)
      = sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (L m) + (-1) * sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero) (L m) :=
    hs2.trans (congrArg (fun x => sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (L m) + x) hm0)
  have eB : sumK LibInt.intR (fun l => (1 : Int) + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) (L m)
      = sumK LibInt.intR (fun l => (1 : Int) + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero) (L m) + (-1) * sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one) (L m) :=
    hs1.trans (congrArg (fun x => sumK LibInt.intR (fun l => (1 : Int) + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero) (L m) + x) hm1)
  rw [eB, eA, OrbProdCnt.len_L m, hc0, hc1]
  lib_int

/-- **adding the three cusps 0, 1, ∞: p − 2 + 3 = p + 1 = #P^1(F_p).** -/
theorem x2_count : (((2 * m + 1 + 1 + 1 : Nat) : Int) - 2) + 3 = ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 := by
  lib_int

end LegendreY2Count

#print axioms LegendreY2Count.y2_count
#print axioms LegendreY2Count.x2_count
