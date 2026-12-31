/-
  lib/acc/AccNoUnit5.lean — T46 shared library, P vs NP cell 5' (round 1481). Units need a gate of degree at least 6.
  A unit on inputs that each lie in exactly two large gates switches P inputs on and Q off; at large gate v it switches
  p v of its inputs on and q v off, and the unit keeps every large gate's count mod 6 (md 6 (p v) = md 6 (q v)).
  If every gate sees at most 5 unit inputs (p v + q v <= 5) the residues force p v = q v (eq_of_small), the double counts 2P = sum p, 2Q = sum q give
  P = Q (no_unit_deg5, halving by LibPsi3.nat_half), so the count of ones does not move and no unit (net change 1 mod 4) exists.
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.acc.AccCoverB
import lib.Psi3
namespace LibAccNoUnit5
set_option autoImplicit false
open LibMod (md)
open LibAccCoverB (sumN)

theorem md6_small (a : Nat) (h : a ≤ 5) : md 6 a = a := by
  match a, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | k + 6, h => exact absurd h (fun h' => Nat.not_succ_le_self 5 (Nat.le_trans (Nat.le_add_left 6 k) h'))

theorem eq_of_small (a b : Nat) (h : a + b ≤ 5) (e : md 6 a = md 6 b) : a = b := by
  rw [md6_small a (Nat.le_trans (Nat.le_add_right a b) h), md6_small b (Nat.le_trans (Nat.le_add_left b a) h)] at e
  exact e

theorem sum_eq (p q : Nat → Nat) (k : Nat) (h : ∀ v, v < k → p v = q v) : ∀ j, j ≤ k → sumN p j = sumN q j
  | 0, _ => rfl
  | j + 1, hj => by
    show sumN p j + p j = sumN q j + q j
    rw [sum_eq p q k h j (Nat.le_of_succ_le hj), h j hj]

/-- **No unit when every large gate sees at most 5 unit inputs:** the numbers switched on and off are equal. -/
theorem no_unit_deg5 (k P Q : Nat) (p q : Nat → Nat) (hP : sumN p k = P + P) (hQ : sumN q k = Q + Q)
    (hs : ∀ v, v < k → p v + q v ≤ 5) (hm : ∀ v, v < k → md 6 (p v) = md 6 (q v)) : P = Q := by
  have e := sum_eq p q k (fun v hv => eq_of_small _ _ (hs v hv) (hm v hv)) k (Nat.le_refl k)
  rw [hP, hQ] at e
  exact LibPsi3.nat_half P Q e

end LibAccNoUnit5
#print axioms LibAccNoUnit5.md6_small
#print axioms LibAccNoUnit5.eq_of_small
#print axioms LibAccNoUnit5.sum_eq
#print axioms LibAccNoUnit5.no_unit_deg5
