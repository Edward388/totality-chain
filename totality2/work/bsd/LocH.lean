/-
  bsd/LocH.lean — BSD goal BB-1q-5b-5a (the local coefficients of E32 as local series of its Hecke character): the
  local coefficients locE p of bsd/AnE32 at a split prime p = 4j + 5 are the coefficients of the local series
  1/((1 - pi T)(1 - conj(pi) T)) for a primary pi above p, and at an inert prime p = 3 mod 4 those of 1/(1 + p T^2):
    two_two     2 (2j) = 4j
    km_eq       2 (2j + 2) + 1 = 4j + 5 (the prime of bsd/LocalCoef.split_local)
    loc_split   locE p n = sk pi (conj pi) n (as a Gaussian integer with imaginary part 0)
    loc_inert   locE p n = dk (-p) n
  Lean 4 core plus bsd/AnE32. Proofs by hand.
-/
import bsd.AnE32

namespace LocH
open Open.BSDF BB1Stmt LocalCoef AnE32

theorem two_two : ∀ j : Nat, 2 * (2 * j) = 4 * j
  | 0 => rfl
  | j + 1 => congrArg (fun x => x + 4) (two_two j)

theorem km_eq (j : Nat) : 2 * (2 * j + 1 + 1) + 1 = 4 * j + 5 :=
  congrArg (fun x => x + 5) (two_two j)

theorem ne_two (j : Nat) : 4 * j + 5 ≠ 2 := fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))

/-- **Split primes: the local coefficients of E32 are those of the local series of psi above p.** -/
theorem loc_split (j : Nat) (hp : LibPrimePow.Prime (4 * j + 5)) :
    ∃ pi : Int × Int, EulerMatch.Primary pi ∧ ∀ n, (locE (4 * j + 5) n, 0) = sk pi (EulerMatch.gconj pi) n := by
  have hk : LibEulerCrit.k (2 * j + 1) + 1 = 4 * j + 5 := km_eq j
  have h1 : LibZp.Prime1 (LibEulerCrit.k (2 * j + 1)) := by
    intro d hd
    rw [hk] at hd ⊢
    exact hp.2 d hd
  obtain ⟨pi, hpr, hs⟩ := split_local (2 * j + 1) h1 (j + 1) rfl
  refine ⟨pi, hpr, fun n => ?_⟩
  rw [hs n, hk]
  unfold locE
  rw [ite_eq_right (ne_two j)]

/-- **Inert primes: the local coefficients of E32 are those of 1/(1 + p T^2).** -/
theorem loc_inert (p : Nat) (hp : LibPrimePow.Prime p) (h4 : p % 4 = 3) (ne : p ≠ 2) :
    ∀ n, locE p n = dk (-(Int.ofNat p)) n := by
  intro n
  unfold locE
  rw [ite_eq_right ne]
  exact inert_local p ⟨hp.1, hp.2⟩ h4 n

end LocH

#print axioms LocH.two_two
#print axioms LocH.km_eq
#print axioms LocH.ne_two
#print axioms LocH.loc_split
#print axioms LocH.loc_inert
