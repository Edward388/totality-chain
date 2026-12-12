/-
  lang/CountC11b — T51 / G4 (b2), (E1b uniform) row 2, step (U1′), the generic vector for the class A
  (O² with H₂ = Hi(2, θ, 2)): **for (α, β) ∈ (O/p)² with H₂(α, β) = 0 and N β ≠ 0, exactly one c with Q(c) = 0 has
  α = c β**, Q(c) = 2 N c + Tr(c̄ θ) + 2:
    Σ_c [Q(c) = 0] · δ(c β, α) = 1,
  since H₂(c β, β) = Q(c) N β (h2_mul), so c β = α forces Q(c) = 0, and lang/CUnique11 gives exactly one c.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CUnique11
import lang.G4Gen
import lib.RingTac

namespace CountC11b

open FTAChain ZMod YMChain FiniteRecChain CUnique11
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- Tr x = 2 x₁ + x₂ in O/p. -/
def trO (x : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (𝔽).add ((𝔽).mul (castZ (𝔽) 2) x.1) x.2

/-- θ in O/p. -/
def th : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1) := ((𝔽).zero, (𝔽).one)

/-- H₂(a, b) = 2 N a + Tr(ā θ b) + 2 N b in O/p. -/
def h2O (a b : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) :=
  (𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) (nO m a)) (trO m (mO m (cO m a) (mO m (th m) b)))) ((𝔽).mul (castZ (𝔽) 2) (nO m b))

/-- Q(c) = 2 N c + Tr(c̄ θ) + 2 in O/p. -/
def qO (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) :=
  (𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) (nO m c)) (trO m (mO m (cO m c) (th m)))) (castZ (𝔽) 2)

/-- **H₂(c β, β) = Q(c) N β.** -/
theorem h2_mul (c b : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : h2O m (mO m c b) b = (𝔽).mul (qO m c) (nO m b) := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨b1, b2⟩ := b
  show ((𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).mul c1 b1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 b2)))) ((𝔽).add ((𝔽).mul c1 b1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 b2))))) ((𝔽).mul ((𝔽).add ((𝔽).mul c1 b1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 b2)))) ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2)))) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2)) ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2)))))) ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).add ((𝔽).mul c1 b1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 b2)))) ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2))) ((𝔽).add ((𝔽).mul ((𝔽).zero) b1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).one) b2))))) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).neg ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2))) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).zero) b2) ((𝔽).mul ((𝔽).one) b1)) ((𝔽).mul ((𝔽).one) b2))))))) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).add ((𝔽).mul c1 b1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 b2)))) ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2))) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).zero) b2) ((𝔽).mul ((𝔽).one) b1)) ((𝔽).mul ((𝔽).one) b2))) ((𝔽).mul ((𝔽).neg ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2))) ((𝔽).add ((𝔽).mul ((𝔽).zero) b1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).one) b2)))))) ((𝔽).mul ((𝔽).neg ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2))) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).zero) b2) ((𝔽).mul ((𝔽).one) b1)) ((𝔽).mul ((𝔽).one) b2)))))) ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).add ((𝔽).mul b1 b1) ((𝔽).mul b1 b2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul b2 b2)))))
    = ((𝔽).mul ((𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).add ((𝔽).mul c1 c1) ((𝔽).mul c1 c2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 c2)))) ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).mul ((𝔽).add c1 c2) ((𝔽).zero)) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).neg c2) ((𝔽).one)))))) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).add c1 c2) ((𝔽).one)) ((𝔽).mul ((𝔽).neg c2) ((𝔽).zero))) ((𝔽).mul ((𝔽).neg c2) ((𝔽).one))))) (castZ (𝔽) 2)) ((𝔽).add ((𝔽).add ((𝔽).mul b1 b1) ((𝔽).mul b1 b2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul b2 b2))))
  lib_ring

/-- the weight [Q(c) = 0] as an integer. -/
def wc2 (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Int := delta LibInt.intR (qO m c) (𝔽).zero

/-- **exactly one admissible c** (H₂(α, β) = 0, N β ≠ 0). -/
theorem count_adm2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (a b : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (hb : nO m b ≠ (𝔽).zero) (hH : h2O m a b = (𝔽).zero) :
    sumK LibInt.intR (fun c => (LibInt.intR).mul (wc2 m c) (delta LibInt.intR (mO m c b) a)) (Pairs.pL m) = 1 := by
  have term : ∀ c, (LibInt.intR).mul (wc2 m c) (delta LibInt.intR (mO m c b) a) = delta LibInt.intR (mO m c b) a := by
    intro c
    by_cases e : mO m c b = a
    · have hc : qO m c = (𝔽).zero := by
        have z : (𝔽).mul (qO m c) (nO m b) = (𝔽).zero := by
          rw [← h2_mul, e]; exact hH
        rcases G4Gen.mul_eq_zero m hpr _ _ z with z1 | z1
        · exact z1
        · exact absurd z1 hb
      unfold wc2
      rw [Pairs.dg_one _ _ hc]
      show (1 : Int) * delta LibInt.intR (mO m c b) a = delta LibInt.intR (mO m c b) a
      exact Int.one_mul _
    · rw [Pairs.dg_zero _ _ e]
      show wc2 m c * 0 = 0
      exact Int.mul_zero _
  rw [sumK_ext LibInt.intR _ _ term]
  exact count_c m hpr a b hb

end CountC11b

#print axioms CountC11b.trO
#print axioms CountC11b.th
#print axioms CountC11b.h2O
#print axioms CountC11b.qO
#print axioms CountC11b.h2_mul
#print axioms CountC11b.wc2
#print axioms CountC11b.count_adm2
