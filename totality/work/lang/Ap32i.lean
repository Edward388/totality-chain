/-
  lang/Ap32i — T47, cycle 567: 32a at inert primes in the same form as at split primes:
  p = 4k + 3 prime ⇒ Σ_x χ(x³ − x) = 0 in ℤ, hence [q^p]η(4z)²η(8z)² = −Σ_x χ(x³ − x) = a_p at every odd prime p.

    chi_sum_inert   x ↦ −x: χ((−x)³ − (−x)) = χ(−1)χ(x³ − x) = −χ(x³ − x), so S = −S
    ap32_inert      etaC p = −Σχ(x³ − x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Ap32
import lang.BaseChange

namespace Hecke32

open FTAChain

theorem chi_sum_inert (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k) + 1 + 1 + 1) :
    YMChain.sumK LibInt.intR (fun x => QChar.chi (2 * k) (CMInert.cub (ZMod.ring (2 * (2 * k) + 1 + 1)) x)) (ConicSum.L (2 * k)) = 0 := by
  let K := ZMod.ring (2 * (2 * k) + 1 + 1)
  let F := fun x => QChar.chi (2 * k) (CMInert.cub K x)
  have hc := CMInert.complete_allZ (2 * (2 * k) + 1 + 1) LibInt.intR
  have hre := FiniteRecChain.reindex LibInt.intR (CMInert.allZ _ _) hc K.neg K.neg (fun x => DetChain.neg_neg' K x)
    (fun x => DetChain.neg_neg' K x) F
  have hm1 : QChar.chi (2 * k) (K.neg K.one) = -1 := BaseChange.chi_negone k (TwoPower.negone_odd' (2 * (2 * k) + 1) k)
  have hodd : ∀ x, F (K.neg x) = LibInt.intR.neg (F x) := fun x => by
    show QChar.chi (2 * k) (CMInert.cub K (K.neg x)) = -QChar.chi (2 * k) (CMInert.cub K x)
    rw [CMInert.cub_neg]
    have e : K.neg (CMInert.cub K x) = K.mul (K.neg K.one) (CMInert.cub K x) := by rw [DetChain.neg_mul_left, K.one_mul]
    rw [e, QChar.chi_mul (2 * k) hpr, hm1]; lib_int
  rw [YMChain.sumK_ext LibInt.intR _ _ hodd, CMInert.sum_neg_fun] at hre
  show YMChain.sumK LibInt.intR F (CMInert.allZ (2 * (2 * k) + 1 + 1) (2 * (2 * k) + 1 + 1 + 1)) = 0
  generalize YMChain.sumK LibInt.intR F (CMInert.allZ (2 * (2 * k) + 1 + 1) (2 * (2 * k) + 1 + 1 + 1)) = S at hre ⊢
  have h2 : 2 * S = 2 * 0 := by
    calc 2 * S = S + S := by lib_int
      _ = -S + S := by rw [show (-S : Int) = LibInt.intR.neg S from rfl, hre]
      _ = 2 * 0 := by lib_int
  exact two_cancel S 0 h2

/-- **32a at every inert prime**: [q^p]η(4z)²η(8z)² = −Σ_x χ(x³ − x) (both 0). -/
theorem ap32_inert (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k) + 1 + 1 + 1) :
    etaC (2 * (2 * k) + 1 + 1 + 1) =
      -YMChain.sumK LibInt.intR (fun x => QChar.chi (2 * k) (CMInert.cub (ZMod.ring (2 * (2 * k) + 1 + 1)) x)) (ConicSum.L (2 * k)) := by
  rw [etaC_inert k hpr, chi_sum_inert k hpr]; rfl

end Hecke32

#print axioms Hecke32.chi_sum_inert
#print axioms Hecke32.ap32_inert
