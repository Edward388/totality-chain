/-
  lang/NormCount11 — T51 / G4 (b2), (E1b uniform) helper: **#{c ∈ 𝔽_p² : N c = −1} = p − χ(−11)** over the pair list
  Pairs.pL (N c = c₁² + c₁c₂ + 3c₂²) — lang/CountP.count restated: swap the two sums and identify CountP.N2 with N.
  (Inert p: p + 1 ideals I_c; split p: p − 1, plus the two π-ideals.)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CountP
import lang.Pairs
import lib.RingTac

namespace NormCount11

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- N c in 𝔽_p. -/
def nrm (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) :=
  (𝔽).add ((𝔽).add ((𝔽).mul c.1 c.1) ((𝔽).mul c.1 c.2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c.2 c.2))

theorem nrm_N2 (x y : Zp (2 * m + 1 + 1)) : nrm m (x, y) = CountP.N2 m x y := by
  show (𝔽).add ((𝔽).add ((𝔽).mul x x) ((𝔽).mul x y)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul y y))
    = (𝔽).add ((𝔽).add ((𝔽).mul x x) ((𝔽).mul x y)) ((𝔽).mul ((𝔽).add (𝔽).one (CountP.two m)) ((𝔽).mul y y))
  unfold CountP.two
  lib_ring

/-- **the count of norm −1 elements of O/p.** -/
theorem count_neg_one (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : CountP.eleven m ≠ (𝔽).zero) :
    sumK LibInt.intR (fun c => delta LibInt.intR (nrm m c) ((𝔽).neg (𝔽).one)) (Pairs.pL m)
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) - chi m ((𝔽).neg (CountP.eleven m)) := by
  unfold Pairs.pL
  rw [Pairs.sum_prodL]
  rw [show sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => delta LibInt.intR (nrm m (a, b)) ((𝔽).neg (𝔽).one))
        (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1))) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1))
      = sumK LibInt.intR (fun b => sumK LibInt.intR (fun a => delta LibInt.intR (CountP.N2 m a b) ((𝔽).neg (𝔽).one))
        (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1))) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) by
    rw [sumK_swap]
    exact sumK_ext LibInt.intR _ _ (fun b => sumK_ext LibInt.intR _ _ (fun a => by rw [nrm_N2]) _) _]
  exact CountP.count m hpr h11

end NormCount11

#print axioms NormCount11.nrm
#print axioms NormCount11.nrm_N2
#print axioms NormCount11.count_neg_one
