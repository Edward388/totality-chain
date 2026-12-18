/-
  hodge/BandCnt.lean — HODGE goal HC-T3d-7 (the band is thin): the band cells of the comparison of the grids k and
  k m in dimension d + 1 number C(k + d + 1, d + 1) - C(k, d + 1) (hodge/CubeCut, hodge/CellBand). By Pascal's rule
  telescoped this is a sum of d + 1 binomials C(k + t, d), t <= d, so it is at most (d + 1) (k + d + 1)^d, against
  the C(k, d + 1) cells of the simplex: the band is a vanishing fraction as k grows.
    sumB          sum_{t < s} C(k + t, d)
    tele          C(k + s, d + 1) = C(k, d + 1) + sum_{t < s} C(k + t, d)
    bin_mono      C(n, d) <= C(n + s, d)
    sumB_le       sum_{t < s} C(k + t, d) <= s C(k + s, d)
    bin_le_pow    C(n, d) <= n^d
    band_le       C(k + d + 1, d + 1) <= C(k, d + 1) + (d + 1) (k + d + 1)^d
  Lean 4 core plus hodge/CornerCnt. Proofs by hand.
-/
import hodge.CornerCnt

namespace BandCnt
open CornerCnt

/-- sum_{t < s} C(k + t, d). -/
def sumB (d k : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => sumB d k s + bin d (k + s)

/-- **Pascal's rule telescoped.** -/
theorem tele (d k : Nat) : ∀ s : Nat, bin (d + 1) (k + s) = bin (d + 1) k + sumB d k s
  | 0 => rfl
  | s + 1 => by
    show bin (d + 1) (k + s) + bin d (k + s) = bin (d + 1) k + (sumB d k s + bin d (k + s))
    rw [tele d k s, Nat.add_assoc]

theorem bin_succ : ∀ d n : Nat, bin d n ≤ bin d (n + 1)
  | 0, 0 => Nat.le_refl 1
  | 0, _ + 1 => Nat.le_refl 1
  | d + 1, n => Nat.le_add_right (bin (d + 1) n) (bin d n)

/-- **C(n, d) <= C(n + s, d).** -/
theorem bin_mono (d n : Nat) : ∀ s : Nat, bin d n ≤ bin d (n + s)
  | 0 => Nat.le_refl _
  | s + 1 => Nat.le_trans (bin_mono d n s) (bin_succ d (n + s))

/-- **sum_{t < s} C(k + t, d) <= s C(k + s, d).** -/
theorem sumB_le (d k : Nat) : ∀ s : Nat, sumB d k s ≤ s * bin d (k + s)
  | 0 => Nat.zero_le _
  | s + 1 => by
    show sumB d k s + bin d (k + s) ≤ (s + 1) * bin d (k + s + 1)
    exact Nat.le_trans (Nat.add_le_add
      (Nat.le_trans (sumB_le d k s) (Nat.mul_le_mul_left s (bin_succ d (k + s))))
      (bin_succ d (k + s))) (Nat.le_of_eq (Nat.succ_mul s (bin d (k + s + 1))).symm)

theorem pow_mono (d : Nat) : ∀ {a b : Nat}, a ≤ b → a ^ d ≤ b ^ d := fun h => by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ d ih => exact Nat.mul_le_mul ih h

/-- **C(n, d) <= n^d.** -/
theorem bin_le_pow : ∀ d n : Nat, bin d n ≤ n ^ d
  | 0, 0 => Nat.le_refl 1
  | 0, _ + 1 => Nat.le_refl 1
  | _ + 1, 0 => Nat.zero_le _
  | d + 1, n + 1 => by
    show bin (d + 1) n + bin d n ≤ (n + 1) ^ d * (n + 1)
    exact Nat.le_trans (Nat.add_le_add
      (Nat.le_trans (bin_le_pow (d + 1) n) (Nat.mul_le_mul_right n (pow_mono d (Nat.le_succ n))))
      (Nat.le_trans (bin_le_pow d n) (pow_mono d (Nat.le_succ n))))
      (Nat.le_of_eq (Nat.mul_succ ((n + 1) ^ d) n).symm)

/-- **The band bound: C(k + d + 1, d + 1) <= C(k, d + 1) + (d + 1) (k + d + 1)^d.** -/
theorem band_le (d k : Nat) : bin (d + 1) (k + (d + 1)) ≤ bin (d + 1) k + (d + 1) * (k + (d + 1)) ^ d := by
  rw [tele d k (d + 1)]
  exact Nat.add_le_add_left
    (Nat.le_trans (sumB_le d k (d + 1)) (Nat.mul_le_mul_left (d + 1) (bin_le_pow d (k + (d + 1))))) _

end BandCnt

#print axioms BandCnt.tele
#print axioms BandCnt.bin_mono
#print axioms BandCnt.sumB_le
#print axioms BandCnt.pow_mono
#print axioms BandCnt.bin_le_pow
#print axioms BandCnt.band_le
