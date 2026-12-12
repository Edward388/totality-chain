/-
  lang/GsUnit — T49 (O3') (i') (a): **Σ_(i<n) w^i = 0 when w^n = 1 and w − 1 is a unit** — in any commutative ring
  (no zero-divisor hypothesis), e.g. ℤ/p^k at w = z^c with red(z^c) ≠ 1 (CycEis.gs_mul: (w − 1)·Σ w^i = w^n − 1).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycEis

namespace GsUnit

open DetChain Frobenius

theorem gs_unit {S : Type} (E : CRing S) (w u : S) (hu : E.mul (E.add w (E.neg E.one)) u = E.one) (n : Nat)
    (hwn : pw E w n = E.one) : CycChar.gs E w n = E.zero := by
  have h := CycEis.gs_mul E w n
  rw [hwn] at h
  calc CycChar.gs E w n = E.mul (E.mul (E.add w (E.neg E.one)) u) (CycChar.gs E w n) := by rw [hu]; lib_ring
    _ = E.mul u (E.mul (E.add w (E.neg E.one)) (CycChar.gs E w n)) := by lib_ring
    _ = E.mul u (E.add E.one (E.neg E.one)) := by rw [h]
    _ = E.zero := by lib_ring

end GsUnit

#print axioms GsUnit.gs_unit
