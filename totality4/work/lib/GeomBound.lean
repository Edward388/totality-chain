/-
  lib/GeomBound.lean — T46 shared library, cycle 149: bounds on geometric series (ordered field).

    gsum r n            Σ_{i<n} rⁱ
    gsum_id             (1 − r) · gsum r n = 1 − rⁿ
    gsum_le             0 ≤ r, 0 ≤ 1 − r ≠ 0 ⇒ gsum r n ≤ (1 − r)⁻¹
    tail_le             c ≥ 0 ⇒ Σ_{i<n} c rⁱ ≤ c (1 − r)⁻¹   (tail sum at rate r)
  (In the style of cauchy_of_rate in agent3 InfVol4D — accumulated-error bound at rate D rⁿ.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.OField
import lib.Gronwall

namespace LibGeomB
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

def gsum (r : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (gsum r n) (LibRing.pw K r n)

theorem gsum_id (r : R) : ∀ n, K.mul (sub K K.one r) (gsum K r n) = sub K K.one (LibRing.pw K r n)
  | 0 => by show K.mul (sub K K.one r) K.zero = sub K K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (sub K K.one r) (K.add (gsum K r n) (LibRing.pw K r n)) = sub K K.one (K.mul (LibRing.pw K r n) r)
    have h := gsum_id r n
    calc K.mul (sub K K.one r) (K.add (gsum K r n) (LibRing.pw K r n))
        = K.add (K.mul (sub K K.one r) (gsum K r n)) (K.mul (sub K K.one r) (LibRing.pw K r n)) := by lib_ring
      _ = K.add (sub K K.one (LibRing.pw K r n)) (K.mul (sub K K.one r) (LibRing.pw K r n)) := by rw [h]
      _ = _ := by lib_ring

theorem pw_nn {r : R} (hr : P.nn r) : ∀ n, P.nn (LibRing.pw K r n)
  | 0 => LibOF.nn_one K P
  | n + 1 => P.nn_mul _ _ (pw_nn hr n) hr

include F in
/-- **Geometric series ≤ (1 − r)⁻¹.** -/
theorem gsum_le {r : R} (hr : P.nn r) (h1 : P.nn (sub K K.one r)) (h0 : sub K K.one r ≠ K.zero) (n : Nat) :
    le K P (gsum K r n) (F.inv (sub K K.one r)) := by
  have hinv := LibOF.nn_inv K P F _ h1 h0
  have hi := F.mul_inv _ h0
  -- gsum = inv·(1 − rⁿ),  inv − gsum = inv·rⁿ ≥ 0
  have e : gsum K r n = K.mul (F.inv (sub K K.one r)) (sub K K.one (LibRing.pw K r n)) := by
    rw [← gsum_id K r n]
    calc gsum K r n = K.mul (K.mul (sub K K.one r) (F.inv (sub K K.one r))) (gsum K r n) := by rw [hi]; lib_ring
      _ = _ := by lib_ring
  unfold le
  rw [e, show sub K (F.inv (sub K K.one r)) (K.mul (F.inv (sub K K.one r)) (sub K K.one (LibRing.pw K r n)))
    = K.mul (F.inv (sub K K.one r)) (LibRing.pw K r n) by lib_ring]
  exact P.nn_mul _ _ hinv (pw_nn K P hr n)

include F in
theorem tail_le {r c : R} (hc : P.nn c) (hr : P.nn r) (h1 : P.nn (sub K K.one r)) (h0 : sub K K.one r ≠ K.zero) (n : Nat) :
    le K P (K.mul c (gsum K r n)) (K.mul c (F.inv (sub K K.one r))) :=
  le_mul_left K P hc (gsum_le K P F hr h1 h0 n)

end LibGeomB

#print axioms LibGeomB.gsum_id
#print axioms LibGeomB.gsum_le
#print axioms LibGeomB.tail_le

#print axioms LibGeomB.pw_nn
