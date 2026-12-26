/-
  lib/acc/AccWires2.lean — T46 shared library, P vs NP cell 5' (round 760). **A quadratic wire bound.** A depth-2
  circuit that XORs MOD_6 counting gates y -> Fm (fm g) (|y and S_g| mod 6) (arbitrary gate functions fm g < 64) and
  computes the second count bit of n inputs has W wires with n * n <= n + 22 W (wires2; wires2_dist for pairwise
  different gate sets, wires2 removes that assumption by merging gates on the same set). So W >= (n^2 - n) / 22.
  Proof: assign every pair of distinct inputs to the heaviest non-affine gate containing both (AccAssign.part), bound
  the pairs each gate wins (AccGateWin.gate_win) and charge them to partner gates (AccCharge.charge).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateWin
namespace LibAccWires2
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccHashSum (gsum_add)
open LibAccSubXor (sub cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccMod3Gates (sz)
open LibAccSubPeriod (Fm affine)
open LibAccAffPair (pair_two)
open LibAccB2Wires43 (nonaff_of)
open LibAccGateMerge (gF merge)
open LibAccAssign (part)
open LibAccAsgBound (aG)
open LibAccCharge (Y charge)
open LibAccGateWin (Pe Wt gate_win blt_of)

/-- **n^2 wires, distinct gate sets.** -/
theorem wires2_dist (n r : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => Fm (fm g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hfm : ∀ g, g < r → fm g < 64)
    (hdist : ∀ g g', g < r → g' < r → g ≠ g' → ∃ j, j < n ∧ S g j ≠ S g' j) :
    n * n ≤ n + 22 * gsum (fun g => sz (S g) n) r := by
  have hp := part n r (Pe n S fm) (Wt n S) (fun x y hx hy hxy => by
    obtain ⟨g, hg, h1, h2, h3⟩ := pair_two n r S (fun g => Fm (fm g)) hC x y hx hy hxy
    have na : affine (fm g) = false := nonaff_of (fm g) 0 h3
    refine ⟨g, hg, ?_⟩
    show ((!affine (fm g) && (S g x && Nat.blt x n)) && (S g y && Nat.blt y n)) = true
    rw [na, h1, h2, blt_of hx, blt_of hy]; rfl)
  let f : Nat → Nat → Nat := fun g G => LibMod.dv (sz (S G) n + 1) (6 * Y n r (Pe n S fm) (Wt n S) g (S G))
  have s1 : gsum (fun g => aG n r (Pe n S fm) (Wt n S) g) r
      ≤ gsum (fun g => gsum (fun G => f g G) r + 16 * sz (S g) n) r :=
    gsum_le _ _ r (fun g hg => gate_win n r S fm hC hfm hdist g hg)
  have s2 : gsum (fun g => gsum (fun G => f g G) r + 16 * sz (S g) n) r
      = gsum (fun g => gsum (fun G => f g G) r) r + 16 * gsum (fun g => sz (S g) n) r := by
    rw [gsum_add, gsum_mul]
  have s3 : gsum (fun g => gsum (fun G => f g G) r) r ≤ 6 * gsum (fun g => sz (S g) n) r :=
    charge n r (Pe n S fm) (Wt n S) S (fun _ => r) (fun _ i => i) (fun _ i _ hi => hi) (fun _ i j _ _ _ e => e)
  rw [hp]
  refine Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq rfl) (Nat.le_trans s1 ?_)) n
  rw [s2]
  have e : 22 * gsum (fun g => sz (S g) n) r = 6 * gsum (fun g => sz (S g) n) r + 16 * gsum (fun g => sz (S g) n) r := by
    generalize gsum (fun g => sz (S g) n) r = W; lib_nat
  rw [e]
  exact Nat.add_le_add_right s3 _

/-- **n^2 wires.** -/
theorem wires2 (n r : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat) (hfm : ∀ g, g < r → fm g < 64)
    (hC : ∀ y : Nat → Bool, xsF (gF n S fm) r y = b2f (cntB y n)) :
    n * n ≤ n + 22 * gsum (fun g => sz (S g) n) r := by
  obtain ⟨r', S', fm', h1, h2, h3, h4, _⟩ := merge n S fm r hfm
  have hC' : ∀ y : Nat → Bool, xsF (fun g y => Fm (fm' g) (cntS (S' g) y n)) r' y = b2f (cntB y n) :=
    fun y => Eq.trans (h1 y) (hC y)
  exact Nat.le_trans (wires2_dist n r' S' fm' hC' h4 h3) (Nat.add_le_add_left (Nat.mul_le_mul_left 22 h2) n)

end LibAccWires2

#print axioms LibAccWires2.wires2_dist
#print axioms LibAccWires2.wires2
