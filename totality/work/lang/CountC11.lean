/-
  lang/CountC11 — T51 / G4 (b2), (E1b uniform) step (U1′), the generic vector: **for (α, β) ∈ (O/p)² with
  N α + N β = 0 and N β ≠ 0, exactly one c with N c = −1 has α = c β**:
    Σ_c [N c + 1 = 0] · δ(c β, α) = 1,
  since c β = α forces N c · N β = N α = −N β, so N c = −1 (cancel N β), and lang/CUnique11 gives exactly one c.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CUnique11
import lang.G4Gen
import lib.RingTac

namespace CountC11

open FTAChain ZMod YMChain FiniteRecChain CUnique11
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- N(x y) = N x · N y in O/p. -/
theorem nO_mul (x y : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : nO m (mO m x y) = (𝔽).mul (nO m x) (nO m y) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  show (𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).mul x1 y1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul x2 y2))))
          ((𝔽).add ((𝔽).mul x1 y1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul x2 y2)))))
        ((𝔽).mul ((𝔽).add ((𝔽).mul x1 y1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul x2 y2))))
          ((𝔽).add ((𝔽).add ((𝔽).mul x1 y2) ((𝔽).mul x2 y1)) ((𝔽).mul x2 y2))))
      ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).add ((𝔽).add ((𝔽).mul x1 y2) ((𝔽).mul x2 y1)) ((𝔽).mul x2 y2))
        ((𝔽).add ((𝔽).add ((𝔽).mul x1 y2) ((𝔽).mul x2 y1)) ((𝔽).mul x2 y2))))
    = (𝔽).mul ((𝔽).add ((𝔽).add ((𝔽).mul x1 x1) ((𝔽).mul x1 x2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul x2 x2)))
        ((𝔽).add ((𝔽).add ((𝔽).mul y1 y1) ((𝔽).mul y1 y2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul y2 y2)))
  lib_ring

/-- the weight [N c + 1 = 0] as an integer. -/
def wc (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Int :=
  delta LibInt.intR ((𝔽).add (nO m c) (𝔽).one) (𝔽).zero

/-- **exactly one admissible c** (N α + N β = 0, N β ≠ 0). -/
theorem count_adm (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (a b : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (hb : nO m b ≠ (𝔽).zero)
    (hN : (𝔽).add (nO m a) (nO m b) = (𝔽).zero) :
    sumK LibInt.intR (fun c => (LibInt.intR).mul (wc m c) (delta LibInt.intR (mO m c b) a)) (Pairs.pL m) = 1 := by
  have term : ∀ c, (LibInt.intR).mul (wc m c) (delta LibInt.intR (mO m c b) a) = delta LibInt.intR (mO m c b) a := by
    intro c
    by_cases e : mO m c b = a
    · have hc : (𝔽).add (nO m c) (𝔽).one = (𝔽).zero := by
        have z : (𝔽).mul ((𝔽).add (nO m c) (𝔽).one) (nO m b) = (𝔽).zero := by
          calc _ = (𝔽).add (nO m (mO m c b)) (nO m b) := by rw [nO_mul]; lib_ring
            _ = (𝔽).zero := by rw [e]; exact hN
        rcases G4Gen.mul_eq_zero m hpr _ _ z with z1 | z1
        · exact z1
        · exact absurd z1 hb
      unfold wc
      rw [Pairs.dg_one _ _ hc]
      show (1 : Int) * delta LibInt.intR (mO m c b) a = delta LibInt.intR (mO m c b) a
      exact Int.one_mul _
    · rw [Pairs.dg_zero _ _ e]
      show wc m c * 0 = 0
      exact Int.mul_zero _
  rw [sumK_ext LibInt.intR _ _ term]
  exact count_c m hpr a b hb

end CountC11

#print axioms CountC11.nO_mul
#print axioms CountC11.wc
#print axioms CountC11.count_adm
