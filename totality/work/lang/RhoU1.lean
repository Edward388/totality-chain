/-
  lang/RhoU1 — T49 (symbols at a prime, step 3): **ρ(u) ≠ 1 when ℓ is a unit in the target**. For a ring map
  ρ : R[C_ℓ]/(N) → F (ℓ prime) with ℓ·1 ≠ 0 in F (the residue characteristic is not ℓ), ρ(u) ≠ 1, since
  Σ_b u^b = 0 in R[C_ℓ]/(N) and ρ(u) = 1 would give ℓ·1 = 0.
    sum_one_rng   Σ_(i<k) 1 = k·1
    rho_u_ne      castN F ℓ ≠ 0 ⇒ ρ(u) ≠ 1
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.PhzModN
import lang.CycTau
import lib.RingTac

namespace RhoU1

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open LibRing (castN)

/-- **Σ_(i<k) 1 = k·1**. -/
theorem sum_one_rng {T : Type} (F : CRing T) : ∀ k, sumK F (fun _ : Nat => F.one) (CycUnit.rng k) = castN F k
  | 0 => rfl
  | k + 1 => by
    show sumK F (fun _ : Nat => F.one) (CycUnit.rng k ++ [k]) = F.add F.one (castN F k)
    rw [sumK_append, sum_one_rng F k]
    show F.add (castN F k) (F.add F.one F.zero) = F.add F.one (castN F k)
    lib_ring

/-- **ρ(u) ≠ 1** for a ring map ρ out of R[C_ℓ]/(N) into a ring where ℓ·1 ≠ 0. -/
theorem rho_u_ne {R : Type} (K : CRing R) (n : Nat) (hpr : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1)
    {T : Type} (F : CRing T) (ρ : CycRing.C K (n + 1) → T)
    (hadd : ∀ x y, ρ ((CycRing.cyc K (n + 1)).add x y) = F.add (ρ x) (ρ y))
    (hmul : ∀ x y, ρ ((CycRing.cyc K (n + 1)).mul x y) = F.mul (ρ x) (ρ y)) (hone : ρ (CycRing.cyc K (n + 1)).one = F.one)
    (hℓF : castN F (n + 1 + 1) ≠ F.zero) : ρ (CycUnit.u K (n + 1)) ≠ F.one := fun e => by
  have h := congrArg ρ (PhzModN.sum_u K n hpr)
  rw [CycTau.hom_sumK (CycRing.cyc K (n + 1)) F ρ hadd, CycTau.hom_zero (CycRing.cyc K (n + 1)) F ρ hadd] at h
  have h1 : sumK F (fun b : Zp (n + 1) => ρ (pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) b.val)) (L (n + 1))
      = sumK F (fun _ : Zp (n + 1) => F.one) (L (n + 1)) :=
    sumK_ext F _ _ (fun b => by
      rw [CycTau.hom_pw (CycRing.cyc K (n + 1)) F ρ hmul hone, e, TwoPower.pwone]) _
  rw [h1] at h
  have h2 : sumK F (fun _ : Zp (n + 1) => F.one) (L (n + 1)) = castN F (n + 1 + 1) := by
    show sumK F (fun _ : Zp (n + 1) => F.one) (CMInert.allZ (n + 1) (n + 1 + 1)) = _
    rw [CycUnit.sum_allZ (n + 1) F _ (n + 1 + 1)]
    exact sum_one_rng F (n + 1 + 1)
  exact hℓF (h2.symm.trans h)

end RhoU1

#print axioms RhoU1.sum_one_rng
#print axioms RhoU1.rho_u_ne
