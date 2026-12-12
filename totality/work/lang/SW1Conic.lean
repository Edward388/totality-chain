/-
  lang/SW1Conic — T51 / G4 (b1) at all n, tool for (sw1b (iii)): the sums V(e) = Σ_y χ(y² − e) over 𝔽_p (p = 2m + 3):
    scale    V(t² e) = V(e) for t ≠ 0 (y ↦ t y and χ(t²) = 1), so V depends only on the square class of e;
    at_sq    V(b²) = −1 when b ≠ −b (ConicSum.conic_sum with (y + b)(y − b));
    total    Σ_e V(e) = 0 (swap the sums, χ(y² − e) = χ(−1) χ(e − y²), shift, Σ χ = 0).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Jacobsthal

namespace SW1Conic

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

def V (e : Zp (2 * m + 1 + 1)) : Int :=
  sumK LibInt.intR (fun y => chi m ((𝔽).add ((𝔽).mul y y) ((𝔽).neg e))) (L m)

/-- **V(t² e) = V(e).** -/
theorem scale (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1))
    (ht : t ≠ (𝔽).zero) (e : Zp (2 * m + 1 + 1)) : V m ((𝔽).mul ((𝔽).mul t t) e) = V m e := by
  have h1 := (Jacobsthal.reindex_mul m hpr t ht
    (fun y => chi m ((𝔽).add ((𝔽).mul y y) ((𝔽).neg ((𝔽).mul ((𝔽).mul t t) e))))).symm
  unfold V
  rw [h1]
  exact sumK_ext LibInt.intR _ _ (fun x => by
    show chi m ((𝔽).add ((𝔽).mul ((𝔽).mul t x) ((𝔽).mul t x)) ((𝔽).neg ((𝔽).mul ((𝔽).mul t t) e)))
      = chi m ((𝔽).add ((𝔽).mul x x) ((𝔽).neg e))
    rw [show (𝔽).add ((𝔽).mul ((𝔽).mul t x) ((𝔽).mul t x)) ((𝔽).neg ((𝔽).mul ((𝔽).mul t t) e))
        = (𝔽).mul ((𝔽).mul t t) ((𝔽).add ((𝔽).mul x x) ((𝔽).neg e)) by lib_ring,
      chi_mul m hpr, chi_sq m hpr t ht]
    lib_int) _

/-- **V(b²) = −1 for b ≠ −b.** -/
theorem at_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b : Zp (2 * m + 1 + 1))
    (hb : b ≠ (𝔽).neg b) : V m ((𝔽).mul b b) = -1 := by
  have h := conic_sum m hpr b ((𝔽).neg b) hb
  unfold V
  rw [← h]
  exact sumK_ext LibInt.intR _ _ (fun x => by
    show chi m ((𝔽).add ((𝔽).mul x x) ((𝔽).neg ((𝔽).mul b b)))
      = chi m ((𝔽).mul ((𝔽).add x b) ((𝔽).add x ((𝔽).neg b)))
    rw [show (𝔽).add ((𝔽).mul x x) ((𝔽).neg ((𝔽).mul b b)) = (𝔽).mul ((𝔽).add x b) ((𝔽).add x ((𝔽).neg b)) by lib_ring]) _


theorem zero_sum : ∀ l : List (Zp (2 * m + 1 + 1)), sumK LibInt.intR (fun _ => (0 : Int)) l = 0
  | [] => rfl
  | _ :: l => by
    show LibInt.intR.add 0 (sumK LibInt.intR (fun _ => (0 : Int)) l) = 0
    rw [zero_sum l]
    rfl

/-- **Σ_e V(e) = 0.** -/
theorem total (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun e => V m e) (L m) = 0 := by
  have hz : sumK LibInt.intR (chi m) (L m) = 0 := chi_sum m hpr
  have inner : ∀ y : Zp (2 * m + 1 + 1),
      sumK LibInt.intR (fun e => chi m ((𝔽).add ((𝔽).mul y y) ((𝔽).neg e))) (L m) = 0 := fun y => by
    have pt : ∀ e : Zp (2 * m + 1 + 1), chi m ((𝔽).add ((𝔽).mul y y) ((𝔽).neg e))
        = LibInt.intR.mul (chi m ((𝔽).neg (𝔽).one)) (chi m ((𝔽).add e ((𝔽).neg ((𝔽).mul y y)))) := fun e => by
      rw [show (𝔽).add ((𝔽).mul y y) ((𝔽).neg e) = (𝔽).mul ((𝔽).neg (𝔽).one) ((𝔽).add e ((𝔽).neg ((𝔽).mul y y))) by lib_ring]
      exact chi_mul m hpr _ _
    rw [sumK_ext LibInt.intR _ _ pt, ← mul_sumK, shift_sum m (chi m) ((𝔽).neg ((𝔽).mul y y)), hz]
    show chi m ((𝔽).neg (𝔽).one) * 0 = 0
    lib_int
  unfold V
  rw [sumK_swap LibInt.intR (fun e y => chi m ((𝔽).add ((𝔽).mul y y) ((𝔽).neg e))) (L m) (L m),
    sumK_ext LibInt.intR _ _ inner]
  exact zero_sum m (L m)

/-- Σ over the first k residues of 1 is k. -/
theorem ones : ∀ k : Nat, sumK LibInt.intR (fun _ => (1 : Int)) (CMInert.allZ (2 * m + 1 + 1) k) = (k : Int)
  | 0 => rfl
  | k + 1 => by
    show sumK LibInt.intR (fun _ => (1 : Int)) (CMInert.allZ (2 * m + 1 + 1) k ++ [ZMod.mk (2 * m + 1 + 1) k]) = ((k + 1 : Nat) : Int)
    rw [CMInert.sumK_app', ones k]
    rfl

/-- **V(0) = p − 1.** -/
theorem at_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    V m (𝔽).zero = ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1 := by
  have pt : ∀ y : Zp (2 * m + 1 + 1), chi m ((𝔽).add ((𝔽).mul y y) ((𝔽).neg (𝔽).zero))
      = LibInt.intR.add 1 (LibInt.intR.mul (-1) (delta LibInt.intR y (𝔽).zero)) := fun y => by
    rw [show (𝔽).add ((𝔽).mul y y) ((𝔽).neg (𝔽).zero) = (𝔽).mul y y by lib_ring]
    by_cases hy : y = (𝔽).zero
    · rw [hy, DetChain.zero_mul', chi_zero]
      show (0 : Int) = 1 + -1 * (if (𝔽).zero = (𝔽).zero then 1 else 0)
      rw [ite_pos' _ _ rfl]; rfl
    · rw [chi_sq m hpr y hy]
      show (1 : Int) = 1 + -1 * (if y = (𝔽).zero then 1 else 0)
      rw [ite_neg' _ _ hy]; rfl
  unfold V
  rw [sumK_ext LibInt.intR _ _ pt, sumK_add, ← mul_sumK]
  have hc := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (𝔽).zero
  have h1 : sumK LibInt.intR (fun _ => (1 : Int)) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) := ones m _
  rw [h1, show sumK LibInt.intR (fun y => delta LibInt.intR y (𝔽).zero) (L m) = 1 from hc]
  show ((2 * m + 1 + 1 + 1 : Nat) : Int) + -1 * 1 = ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1
  lib_int

end SW1Conic

#print axioms SW1Conic.V
#print axioms SW1Conic.scale
#print axioms SW1Conic.at_sq
#print axioms SW1Conic.zero_sum
#print axioms SW1Conic.total
#print axioms SW1Conic.ones
#print axioms SW1Conic.at_zero
