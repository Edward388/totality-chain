/-
  lang/InertCnt11b — T51 / G4 (b2), (E1b uniform) row 2, step (U1′) at an inert prime (χ(−11) = −1), class A
  (O² with H₂ = Hi(2, θ, 2)): **a vector (α, β) of (O/p)² with H₂(α, β) = 0 lies in exactly one ideal I_c
  (Q(c) = 0), or in all p + 1 of them when it is 0**:
    Σ_c [Q(c) = 0] · [c β = α] = if (α, β) = 0 then p + 1 else 1.
  β ≠ 0 ⇒ N β ≠ 0 (lang/NormZero11) ⇒ one c (lang/CountC11b); β = 0 ⇒ 2 N α = 0 ⇒ α = 0, and the count is
  #{Q(c) = 0} = p + 1 (lang/QCount11).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.CountC11b
import lang.QCount11
import lang.InertCnt11
import lib.RingTac
import lib.IntRing

namespace InertCnt11b

open FTAChain ZMod YMChain FiniteRecChain QChar CUnique11 CountC11b
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem h2_zero (a1 a2 : Zp (2 * m + 1 + 1)) :
    h2O m (a1, a2) ((𝔽).zero, (𝔽).zero) = (𝔽).mul (castZ (𝔽) 2) (nO m (a1, a2)) := by
  show ((𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).add ((𝔽).mul a1 a1) ((𝔽).mul a1 a2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul a2 a2)))) ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).mul ((𝔽).add a1 a2) ((𝔽).add ((𝔽).mul ((𝔽).zero) ((𝔽).zero)) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).one) ((𝔽).zero)))))) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).neg a2) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).zero) ((𝔽).zero)) ((𝔽).mul ((𝔽).one) ((𝔽).zero))) ((𝔽).mul ((𝔽).one) ((𝔽).zero)))))))) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).add a1 a2) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).zero) ((𝔽).zero)) ((𝔽).mul ((𝔽).one) ((𝔽).zero))) ((𝔽).mul ((𝔽).one) ((𝔽).zero)))) ((𝔽).mul ((𝔽).neg a2) ((𝔽).add ((𝔽).mul ((𝔽).zero) ((𝔽).zero)) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).one) ((𝔽).zero))))))) ((𝔽).mul ((𝔽).neg a2) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).zero) ((𝔽).zero)) ((𝔽).mul ((𝔽).one) ((𝔽).zero))) ((𝔽).mul ((𝔽).one) ((𝔽).zero))))))) ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).zero) ((𝔽).zero)) ((𝔽).mul ((𝔽).zero) ((𝔽).zero))) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).zero) ((𝔽).zero))))))
    = ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).add ((𝔽).mul a1 a1) ((𝔽).mul a1 a2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul a2 a2))))
  lib_ring

theorem two_eq : CountP.two m = castZ (𝔽) 2 := by
  unfold CountP.two
  lib_ring

/-- **the inert count, row 2.** -/
theorem inert_count2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : chi m ((𝔽).neg (CountP.eleven m)) = -1)
    (a b : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (hH : h2O m a b = (𝔽).zero) :
    sumK LibInt.intR (fun c => (LibInt.intR).mul (wc2 m c) (delta LibInt.intR (mO m c b) a)) (Pairs.pL m)
      = if a = ((𝔽).zero, (𝔽).zero) ∧ b = ((𝔽).zero, (𝔽).zero) then ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 else 1 := by
  have hns := InertCnt11.no_root m hpr hin
  obtain ⟨b1, b2⟩ := b
  obtain ⟨a1, a2⟩ := a
  by_cases hb : (b1, b2) = ((𝔽).zero, (𝔽).zero)
  · have eb1 : b1 = (𝔽).zero := congrArg Prod.fst hb
    have eb2 : b2 = (𝔽).zero := congrArg Prod.snd hb
    have hNa : nO m (a1, a2) = (𝔽).zero := by
      rw [eb1, eb2, h2_zero] at hH
      rcases G4Gen.mul_eq_zero m hpr _ _ hH with z | z
      · exact absurd (by rw [two_eq]; exact z) (CountP.two_nz m hpr)
      · exact z
    obtain ⟨ea1, ea2⟩ := NormZero11.norm_zero m hpr hns a1 a2 hNa
    rw [ea1, ea2, eb1, eb2, FiniteRecChain.ite_pos' _ _ ⟨rfl, rfl⟩]
    have term : ∀ c, (LibInt.intR).mul (wc2 m c) (delta LibInt.intR (mO m c ((𝔽).zero, (𝔽).zero)) ((𝔽).zero, (𝔽).zero))
        = delta LibInt.intR (qO m c) (𝔽).zero := by
      intro c
      have z : mO m c ((𝔽).zero, (𝔽).zero) = ((𝔽).zero, (𝔽).zero) := by
        obtain ⟨c1, c2⟩ := c
        exact Prod.ext (by show (𝔽).add ((𝔽).mul c1 (𝔽).zero) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 (𝔽).zero))) = (𝔽).zero; lib_ring)
          (by show (𝔽).add ((𝔽).add ((𝔽).mul c1 (𝔽).zero) ((𝔽).mul c2 (𝔽).zero)) ((𝔽).mul c2 (𝔽).zero) = (𝔽).zero; lib_ring)
      rw [z, Pairs.dg_one _ _ rfl]
      show delta LibInt.intR (qO m c) (𝔽).zero * 1 = delta LibInt.intR (qO m c) (𝔽).zero
      lib_int
    rw [sumK_ext LibInt.intR _ _ term, QCount11.count_q m hpr (by
      rw [InertCnt11.eleven_eq]; intro e; exact hns (𝔽).zero (by rw [show castZ (𝔽) (-11) = (𝔽).neg (castZ (𝔽) 11) by lib_ring, e]; lib_ring)), hin]
    lib_int
  · have hnb : nO m (b1, b2) ≠ (𝔽).zero := fun e => by
      obtain ⟨e1, e2⟩ := NormZero11.norm_zero m hpr hns b1 b2 e
      exact hb (by rw [e1, e2])
    rw [FiniteRecChain.ite_neg' _ _ (fun h => hb h.2)]
    exact count_adm2 m hpr (a1, a2) (b1, b2) hnb hH

end InertCnt11b

#print axioms InertCnt11b.h2_zero
#print axioms InertCnt11b.two_eq
#print axioms InertCnt11b.inert_count2
