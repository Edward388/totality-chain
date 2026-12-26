/-
  lib/acc/AccTBLen.lean — T46 shared library, P vs NP cell 5' (round 709). **Length of the b2 template.** The
  Sigma_3-SAT instance carrying bit 1 of the count of n bits, at code width W, has length
  |tB W n| = n (130 W + 164) + 7 W + 14 (len_tB). So the lower bounds sig3_top6 and sig3_nlogn are stated at an
  input length N = Theta(n W), W = ceil(log2 (n + 4)).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Mod3
namespace LibAccTBLen
set_option autoImplicit false
open LibAccBinCnf (lenCl sumL len_tmpl tCnfB cst len_cst)
open LibAccSig3Bin (hdr)
open LibAccSig3Mod3 (tB)
open LibAccB2Proj (tmplB)
open LibAccB2Cnf (ctr steps g3)
open LibAccNechCount (rng)
open LibAccMcsp (mapB)
open LibAccProjG3 (len_app)

theorem len_hdr : ∀ W, (hdr W).length = W + 1
  | 0 => rfl
  | W + 1 => by show (hdr W).length + 1 = W + 1 + 1; rw [len_hdr W]

theorem sumL_app {α : Type} (f : α → Nat) : ∀ a b : List α, sumL f (a ++ b) = sumL f a + sumL f b
  | [], b => (Nat.zero_add _).symm
  | x :: a, b => by
    show f x + sumL f (a ++ b) = f x + sumL f a + sumL f b
    rw [sumL_app f a b, Nat.add_assoc]

theorem sum_units (W : Nat) : ∀ n,
    sumL (lenCl W) (mapB (fun p => [((.inr p : Bool ⊕ Nat), (0, p))]) (rng n)) = n * (4 + 2 * W)
  | 0 => (Nat.zero_mul _).symm
  | n + 1 => by
    show 2 + 1 * (2 + 2 * W) + sumL (lenCl W) (mapB (fun p => [((.inr p : Bool ⊕ Nat), (0, p))]) (rng n))
      = (n + 1) * (4 + 2 * W)
    rw [sum_units W n, show (n + 1) * (4 + 2 * W) = n * (4 + 2 * W) + (4 + 2 * W) from Nat.succ_mul n _]
    generalize n * (4 + 2 * W) = a; generalize W = b; lib_nat

theorem sum_g3 (W : Nat) (f : Bool → Bool → Bool → Bool) (p q s r : Nat × Nat) :
    sumL (lenCl W) (LibAccMcsp.mapB (LibAccMcsp.mapB LibAccBinCnf.cLit) (g3 f p q s r)) = 8 * (10 + 8 * W) := by
  show 2 + 4 * (2 + 2 * W) + (2 + 4 * (2 + 2 * W) + (2 + 4 * (2 + 2 * W) + (2 + 4 * (2 + 2 * W) +
    (2 + 4 * (2 + 2 * W) + (2 + 4 * (2 + 2 * W) + (2 + 4 * (2 + 2 * W) + (2 + 4 * (2 + 2 * W) + 0))))))) = 8 * (10 + 8 * W)
  generalize W = b; lib_nat

theorem map_app' {α β : Type} (f : α → β) : ∀ a b : List α, mapB f (a ++ b) = mapB f a ++ mapB f b :=
  LibAccBinCnf.map_app f

theorem sum_steps (W : Nat) : ∀ n,
    sumL (lenCl W) (mapB (mapB LibAccBinCnf.cLit) (steps n)) = n * (16 * (10 + 8 * W))
  | 0 => (Nat.zero_mul _).symm
  | n + 1 => by
    show sumL (lenCl W) (mapB (mapB LibAccBinCnf.cLit) (steps n ++
      (g3 LibAccB2Cnf.fa (2, n) (3, n) (0, n) (2, n + 1) ++ g3 LibAccB2Cnf.fb (2, n) (3, n) (0, n) (3, n + 1))))
      = (n + 1) * (16 * (10 + 8 * W))
    rw [map_app', map_app', sumL_app, sumL_app, sum_steps W n, sum_g3, sum_g3]
    rw [show (n + 1) * (16 * (10 + 8 * W)) = n * (16 * (10 + 8 * W)) + 16 * (10 + 8 * W) from Nat.succ_mul n _]
    generalize n * (16 * (10 + 8 * W)) = a; generalize W = b; lib_nat

theorem sum_ctr (W n : Nat) : sumL (lenCl W) (mapB (mapB LibAccBinCnf.cLit) (ctr n)) = 3 * (4 + 2 * W) + n * (16 * (10 + 8 * W)) := by
  show 2 + 1 * (2 + 2 * W) + (2 + 1 * (2 + 2 * W) + sumL (lenCl W) (mapB (mapB LibAccBinCnf.cLit) (steps n ++ [[(true, (3, n))]])))
    = 3 * (4 + 2 * W) + n * (16 * (10 + 8 * W))
  rw [map_app', sumL_app, sum_steps]
  show 2 + 1 * (2 + 2 * W) + (2 + 1 * (2 + 2 * W) + (n * (16 * (10 + 8 * W)) + (2 + 1 * (2 + 2 * W) + 0)))
    = 3 * (4 + 2 * W) + n * (16 * (10 + 8 * W))
  generalize n * (16 * (10 + 8 * W)) = a; generalize W = b; lib_nat

/-- **Length of the b2 template.** -/
theorem len_tB (W n : Nat) : (tB W n).length = n * (130 * W + 164) + 7 * W + 14 := by
  show (cst (hdr W) ++ tCnfB W (tmplB n)).length = _
  rw [len_app, len_cst, len_hdr, len_tmpl, tmplB, sumL_app, sum_units, sum_ctr]
  have e : n * (130 * W + 164) = n * (4 + 2 * W) + n * (16 * (10 + 8 * W)) := by
    rw [← Nat.left_distrib, show 4 + 2 * W + 16 * (10 + 8 * W) = 130 * W + 164 by generalize W = b; lib_nat]
  rw [e]
  generalize n * (4 + 2 * W) = a; generalize n * (16 * (10 + 8 * W)) = c; generalize W = b; lib_nat

end LibAccTBLen

#print axioms LibAccTBLen.len_hdr
#print axioms LibAccTBLen.sumL_app
#print axioms LibAccTBLen.sum_units
#print axioms LibAccTBLen.sum_g3
#print axioms LibAccTBLen.map_app'
#print axioms LibAccTBLen.sum_steps
#print axioms LibAccTBLen.sum_ctr
#print axioms LibAccTBLen.len_tB
