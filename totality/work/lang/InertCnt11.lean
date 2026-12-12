/-
  lang/InertCnt11 — T51 / G4 (b2), (E1b uniform) step (U1′) at an inert prime (χ(−11) = −1): **a vector (α, β) of
  (O/p)² with N α + N β = 0 lies in exactly one ideal I_c (N c = −1), or in all p + 1 of them when it is 0**:
    Σ_c [N c = −1] · [c β = α] = if (α, β) = 0 then p + 1 else 1.
  β ≠ 0 ⇒ N β ≠ 0 (lang/NormZero11) ⇒ one c (lang/CountC11); β = 0 ⇒ N α = 0 ⇒ α = 0, and the count is
  #{N c = −1} = p − χ(−11) = p + 1 (lang/NormCount11).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.CountC11
import lang.NormZero11
import lang.NormCount11
import lib.RingTac
import lib.IntRing

namespace InertCnt11

open FTAChain ZMod YMChain FiniteRecChain QChar CUnique11 CountC11
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem eleven_eq : CountP.eleven m = castZ (𝔽) 11 := by
  unfold CountP.eleven CountP.four CountP.two
  lib_ring

/-- inert: −11 is not a square. -/
theorem no_root (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : chi m ((𝔽).neg (CountP.eleven m)) = -1) (t : Zp (2 * m + 1 + 1)) :
    (𝔽).mul t t ≠ castZ (𝔽) (-11) := fun e => by
  have e' : (𝔽).neg (CountP.eleven m) = (𝔽).mul t t := by
    rw [e, eleven_eq]; lib_ring
  by_cases ht : t = (𝔽).zero
  · rw [ht, show (𝔽).mul (𝔽).zero (𝔽).zero = (𝔽).zero by lib_ring] at e'
    rw [e'] at hin
    have z : chi m (𝔽).zero = 0 := chi_zero m
    rw [z] at hin
    exact absurd hin (fun h => Int.noConfusion h)
  · rw [e', QChar.chi_sq m hpr t ht] at hin
    exact absurd hin (fun h => Int.noConfusion h)

/-- [n + 1 = 0] = [n = −1]. -/
theorem d_shift (n : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR ((𝔽).add n (𝔽).one) (𝔽).zero = delta LibInt.intR n ((𝔽).neg (𝔽).one) := by
  by_cases h : n = (𝔽).neg (𝔽).one
  · rw [Pairs.dg_one _ _ h, Pairs.dg_one _ _ (by rw [h]; lib_ring)]
  · rw [Pairs.dg_zero _ _ h, Pairs.dg_zero _ _ (fun e => h (by
      calc n = (𝔽).add ((𝔽).add n (𝔽).one) ((𝔽).neg (𝔽).one) := by lib_ring
        _ = (𝔽).neg (𝔽).one := by rw [e]; lib_ring))]

/-- **the inert count.** -/
theorem inert_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : chi m ((𝔽).neg (CountP.eleven m)) = -1)
    (a b : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (hN : (𝔽).add (nO m a) (nO m b) = (𝔽).zero) :
    sumK LibInt.intR (fun c => (LibInt.intR).mul (wc m c) (delta LibInt.intR (mO m c b) a)) (Pairs.pL m)
      = if a = ((𝔽).zero, (𝔽).zero) ∧ b = ((𝔽).zero, (𝔽).zero) then ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 else 1 := by
  have hns := no_root m hpr hin
  obtain ⟨b1, b2⟩ := b
  obtain ⟨a1, a2⟩ := a
  by_cases hb : (b1, b2) = ((𝔽).zero, (𝔽).zero)
  · have eb1 : b1 = (𝔽).zero := congrArg Prod.fst hb
    have eb2 : b2 = (𝔽).zero := congrArg Prod.snd hb
    have hNa : nO m (a1, a2) = (𝔽).zero := by
      rw [eb1, eb2] at hN
      have z0 : nO m ((𝔽).zero, (𝔽).zero) = (𝔽).zero := by
        show (𝔽).add ((𝔽).add ((𝔽).mul (𝔽).zero (𝔽).zero) ((𝔽).mul (𝔽).zero (𝔽).zero))
          ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (𝔽).zero (𝔽).zero)) = (𝔽).zero
        lib_ring
      calc nO m (a1, a2) = (𝔽).add (nO m (a1, a2)) (nO m ((𝔽).zero, (𝔽).zero)) := by
            rw [z0]; generalize nO m (a1, a2) = t; lib_ring
        _ = (𝔽).zero := hN
    obtain ⟨ea1, ea2⟩ := NormZero11.norm_zero m hpr hns a1 a2 hNa
    rw [ea1, ea2, eb1, eb2, FiniteRecChain.ite_pos' _ _ ⟨rfl, rfl⟩]
    have term : ∀ c, (LibInt.intR).mul (wc m c) (delta LibInt.intR (mO m c ((𝔽).zero, (𝔽).zero)) ((𝔽).zero, (𝔽).zero))
        = delta LibInt.intR (NormCount11.nrm m c) ((𝔽).neg (𝔽).one) := by
      intro c
      have z : mO m c ((𝔽).zero, (𝔽).zero) = ((𝔽).zero, (𝔽).zero) := by
        obtain ⟨c1, c2⟩ := c
        unfold mO
        exact Prod.ext (by show (𝔽).add ((𝔽).mul c1 (𝔽).zero) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 (𝔽).zero))) = (𝔽).zero; lib_ring)
          (by show (𝔽).add ((𝔽).add ((𝔽).mul c1 (𝔽).zero) ((𝔽).mul c2 (𝔽).zero)) ((𝔽).mul c2 (𝔽).zero) = (𝔽).zero; lib_ring)
      rw [z, Pairs.dg_one _ _ rfl]
      unfold wc
      rw [d_shift]
      show delta LibInt.intR (nO m c) ((𝔽).neg (𝔽).one) * 1 = delta LibInt.intR (nO m c) ((𝔽).neg (𝔽).one)
      lib_int
    rw [sumK_ext LibInt.intR _ _ term, NormCount11.count_neg_one m hpr (by
      rw [eleven_eq]; intro e; exact hns (𝔽).zero (by rw [show castZ (𝔽) (-11) = (𝔽).neg (castZ (𝔽) 11) by lib_ring, e]; lib_ring)), hin]
    lib_int
  · have hnb : nO m (b1, b2) ≠ (𝔽).zero := fun e => by
      obtain ⟨e1, e2⟩ := NormZero11.norm_zero m hpr hns b1 b2 e
      exact hb (by rw [e1, e2])
    rw [FiniteRecChain.ite_neg' _ _ (fun h => hb h.2)]
    exact count_adm m hpr (a1, a2) (b1, b2) hnb hN

end InertCnt11

#print axioms InertCnt11.eleven_eq
#print axioms InertCnt11.no_root
#print axioms InertCnt11.d_shift
#print axioms InertCnt11.inert_count
