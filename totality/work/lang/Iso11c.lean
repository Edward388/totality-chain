/-
  lang/Iso11c — T51 / G4 (b2), step (E1b-i'): **p ≠ 11 removes the hypothesis of Iso11b**: for p = 2m + 3 prime, p ≠ 11,
  11 · 1 ≠ 0 in 𝔽_p, the discriminant of −x² − x − 3 is −11 · 1, and so p | u² + v² + v + 3 for some u, v.
    md11       11 mod p ≠ 0 for p = 2m + 3 ≠ 11 (p = 3, 5, 7, 9 by evaluation, p > 11 since 11 < p)
    e11_ne     11 · 1 ≠ 0 in ℤ/p
    disc11     (−1)² − 4(−1)(−3) = −(11 · 1)
    zero_div11 ∃ u v, p | u·u + (v·v + v + 3)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Iso11b

namespace Iso11c

open FTAChain ZMod YMChain FiniteRecChain

theorem md11 : ∀ m : Nat, m ≠ 4 → md (2 * m + 1 + 1) 11 ≠ 0
  | 0, _ => fun e => Nat.noConfusion (show 2 = 0 from e)
  | 1, _ => fun e => Nat.noConfusion (show 1 = 0 from e)
  | 2, _ => fun e => Nat.noConfusion (show 4 = 0 from e)
  | 3, _ => fun e => Nat.noConfusion (show 2 = 0 from e)
  | 4, h => absurd rfl h
  | k + 5, _ => by
    have hlt : 11 < 2 * (k + 5) + 1 + 1 + 1 := by
      rw [show 2 * (k + 5) + 1 + 1 + 1 = (2 * k + 1 + 11) + 1 by lib_nat]
      exact Nat.succ_le_succ (Nat.le_add_left 11 (2 * k + 1))
    rw [md_small (2 * (k + 5) + 1 + 1) 11 hlt]
    exact fun e => Nat.noConfusion e

variable (m : Nat)

theorem e11_ne (h11 : m ≠ 4) : (Frobenius.nsm (ring (2 * m + 1 + 1)) 11 (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := fun e =>
  md11 m h11 ((ZMod.nsm_one_val (2 * m + 1 + 1) 11).symm.trans (congrArg Subtype.val e))

theorem disc11 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one))))) = (ring (2 * m + 1 + 1)).neg (Frobenius.nsm (ring (2 * m + 1 + 1)) 11 (ring (2 * m + 1 + 1)).one) := by
  show _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).zero) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one)
  lib_ring

/-- **p | u² + v² + v + 3 for some u, v, for every prime p = 2m + 3 ≠ 11.** -/
theorem zero_div11 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h11 : m ≠ 4) :
    ∃ u v : Nat, Dv (2 * m + 1 + 1 + 1) (u * u + (v * v + v + 3)) :=
  Iso11b.zero_div m hpr (by rw [disc11 m]; exact PencilClosed.negnz m _ (e11_ne m h11))

end Iso11c

#print axioms Iso11c.md11
#print axioms Iso11c.e11_ne
#print axioms Iso11c.disc11
#print axioms Iso11c.zero_div11
