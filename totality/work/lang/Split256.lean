/-
  lang/Split256 — T48, cycle 724: **Σχ(x⁵ − x) = 2χ(σ³h)·Σχ(z³ + 4z² + 2z)** in 𝔽_p with i² = −1, s² = −i, 2h = 1, σ = 2si
  (Genus2.g2_split + Q256.quot_sub for σ and −σ; χ(−1) = χ(i²) = 1): the genus-2 point count is twice the 256a count, twisted.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Genus2

namespace Split256

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount

variable (m : Nat)

theorem split256 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) :
    sumK LibInt.intR (fun x => chi m ((K m).add ((K m).mul ((K m).mul ((K m).mul ((K m).mul x x) x) x) x) ((K m).neg x))) (ConicSum.L m)
      = 2 * (chi m ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) * sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (ConicSum.L m)) := by
  obtain ⟨hi0, hs0, hsi, h2⟩ := Genus2.nz m hpr h hh i s hi hs
  have hsg : ((K m).mul ((K m).add s s) i) ≠ (K m).zero := fun e0 => hsi (by
    have : (K m).mul ((K m).add (K m).one (K m).one) ((K m).mul s i) = (K m).zero := by rw [← e0]; lib_ring
    rcases G4Gen.mul_eq_zero m hpr _ _ this with e1 | e1
    · exact absurd e1 h2
    · exact e1)
  have hnsg : (K m).neg ((K m).mul ((K m).add s s) i) ≠ (K m).zero := fun e0 => hsg (by rw [show ((K m).mul ((K m).add s s) i) = (K m).neg ((K m).neg ((K m).mul ((K m).add s s) i)) by lib_ring, e0]; lib_ring)
  have hm1 : chi m ((K m).neg (K m).one) = 1 := by
    rw [show (K m).neg (K m).one = (K m).mul i i by rw [show (K m).mul i i = (K m).add ((K m).add ((K m).mul i i) (K m).one) ((K m).neg (K m).one) by lib_ring, hi]; lib_ring]
    exact QChar.chi_sq m hpr i hi0
  have hneg : chi m ((K m).mul ((K m).mul ((K m).mul ((K m).neg ((K m).mul ((K m).add s s) i)) ((K m).neg ((K m).mul ((K m).add s s) i))) ((K m).neg ((K m).mul ((K m).add s s) i))) h) = chi m ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) := by
    rw [show ((K m).mul ((K m).mul ((K m).mul ((K m).neg ((K m).mul ((K m).add s s) i)) ((K m).neg ((K m).mul ((K m).add s s) i))) ((K m).neg ((K m).mul ((K m).add s s) i))) h) = (K m).mul ((K m).neg (K m).one) ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) by lib_ring, chi_mul m hpr, hm1]; lib_int
  rw [Genus2.g2_split m hpr h hh i s hi hs]
  have q1 : sumK LibInt.intR (fun X => chi m ((K m).mul ((K m).add ((K m).mul ((K m).add (K m).one (K m).one) ((K m).mul X X)) ((K m).neg ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)))) ((K m).add ((K m).mul ((K m).add (K m).one (K m).one) X) ((K m).neg ((K m).mul ((K m).add (K m).one (K m).one) ((K m).mul ((K m).add s s) i)))))) (ConicSum.L m) = chi m ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) * sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (ConicSum.L m) :=
    Q256.quot_sub m hpr _ h hsg hh
  have q2 : sumK LibInt.intR (fun X => chi m ((K m).mul ((K m).add ((K m).mul ((K m).add (K m).one (K m).one) ((K m).mul X X)) ((K m).neg ((K m).mul ((K m).neg ((K m).mul ((K m).add s s) i)) ((K m).neg ((K m).mul ((K m).add s s) i))))) ((K m).add ((K m).mul ((K m).add (K m).one (K m).one) X) ((K m).neg ((K m).mul ((K m).add (K m).one (K m).one) ((K m).neg ((K m).mul ((K m).add s s) i))))))) (ConicSum.L m) = chi m ((K m).mul ((K m).mul ((K m).mul ((K m).neg ((K m).mul ((K m).add s s) i)) ((K m).neg ((K m).mul ((K m).add s s) i))) ((K m).neg ((K m).mul ((K m).add s s) i))) h) * sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (ConicSum.L m) :=
    Q256.quot_sub m hpr _ h hnsg hh
  rw [q1, q2, hneg]
  lib_int

end Split256

#print axioms Split256.split256
