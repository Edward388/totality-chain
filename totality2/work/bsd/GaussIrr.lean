/-
  bsd/GaussIrr.lean — T39 goal BB-1q-4b (toward the primary factorization in Z[i]): a Gaussian integer whose norm is a
  rational prime p is irreducible (irr_of_prime): a divisor d of a with a = d c has N(d) N(c) = p, so N(d) = 1 (d is
  a unit, bsd/GaussNorm.unit_of_norm1) or N(c) = 1 (then d = a conj(c), so a divides d).
    normN        the norm is a natural number
    g_mul_one    d 1 = d
    irr_of_prime
  Lean 4 core plus bsd/GaussPrime, bsd/GaussNorm, lib/IntOrder. Proofs by hand.
-/
import bsd.GaussPrime
import bsd.GaussNorm
import lib.IntOrder

namespace GaussIrr
open LibInt EulerMatch GaussEuclid GaussPrime GaussNorm

/-- The norm is a natural number. -/
theorem normN (u : Int × Int) : ∃ n : Nat, gnormI u = Int.ofNat n := by
  obtain ⟨a, ha⟩ := LibIntOrder.sq_nonneg' u.1
  obtain ⟨b, hb⟩ := LibIntOrder.sq_nonneg' u.2
  refine ⟨a + b, ?_⟩
  show u.1 * u.1 + u.2 * u.2 = Int.ofNat (a + b)
  have ha' : u.1 * u.1 = Int.ofNat a := ha
  have hb' : u.2 * u.2 = Int.ofNat b := hb
  rw [ha', hb']
  all_goals rfl

/-- d 1 = d. -/
theorem g_mul_one (d : Int × Int) : gmul d (1, 0) = d := by
  show (d.1 * 1 - d.2 * 0, d.1 * 0 + d.2 * 1) = (d.1, d.2)
  exact pe _ _ _ _ (by lib_int) (by lib_int)

/-- **A Gaussian integer of prime norm is irreducible.** -/
theorem irr_of_prime (a : Int × Int) (p : Nat) (hn : gnormI a = Int.ofNat p)
    (hp : ∀ x y : Nat, x * y = p → x = 1 ∨ y = 1) : GIrr a := by
  intro d hd
  obtain ⟨c, hc⟩ := hd
  obtain ⟨nd, hnd⟩ := normN d
  obtain ⟨nc, hnc⟩ := normN c
  have e : Int.ofNat p = Int.ofNat (nd * nc) := by
    rw [← hn, hc, norm_mul, hnd, hnc]
    all_goals rfl
  cases hp nd nc (Int.ofNat.inj e).symm with
  | inl h1 =>
    refine Or.inl ⟨conj d, unit_of_norm1 d ?_⟩
    rw [hnd, h1]
    all_goals rfl
  | inr h1 =>
    refine Or.inr ⟨conj c, ?_⟩
    have u : gmul c (conj c) = (1, 0) := unit_of_norm1 c (by rw [hnc, h1]; all_goals rfl)
    rw [hc, id4, u, g_mul_one]

end GaussIrr

#print axioms GaussIrr.normN
#print axioms GaussIrr.g_mul_one
#print axioms GaussIrr.irr_of_prime
