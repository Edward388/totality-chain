/-
  lib/acc/AccRowCount.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (B), row failures at
  one column): for the line (x, h), a column parameter a and a node t_j, the row test of node t_j on the shifted grid
  (line base x − e h, row b = t_j − c, test parameter a + e) is counted over all (h1, h2, c, e). For c ≠ t_j the row
  (base, direction) is uniform over (h1, h2) (cnt_pair_aff), so the count is the number FAt (a + e) of failing tests
  with that parameter; the one value c = t_j is counted fully (sum_t0); the sum over e of FAt (a + e) is the number FT
  of all failing tests (sumN_shift). Result (row_count): at most |E| · FT + |E| · |H|^2.
    FAt, rowFailE, inner_h, sum_c, row_count
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccShiftPoly

namespace LibAccRowCount
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccMarkov LibAccAffBij LibAccSZMulti
open LibAccGridVote LibAccRowFail LibAccStrongMaj LibAccBilin LibAccShiftPoly

variable {R : Type} (F : FFData R)

/-- Failing tests with parameter s. -/
def FAt (ts : List R) (f : List R → R) (m : Nat) (s : R) : Nat :=
  sumN (fun d => cntB (fun b => !(testOK F ts f b d s)) (polysL F.els m)) (polysL F.els m)

/-- The row test of node tj on the shifted grid fails. -/
def rowFailE (ts : List R) (f : List R → R) (x h : List R) (a tj c e : R) (h2 h1 : List R) : Bool :=
  !(testOK F ts f (aff F (aff F x (F.K.neg e) h) (sub F.K tj c) h1) (aff F h (sub F.K tj c) h2) (F.K.add a e))

theorem inner_h (ts : List R) (f : List R → R) (m : Nat) (x h : List R) (a tj c e : R) (hne : c ≠ tj) :
    sumN (fun h2 => cntB (rowFailE F ts f x h a tj c e h2) (polysL F.els m)) (polysL F.els m) =
      FAt F ts f m (F.K.add a e) :=
  cnt_pair_aff F (fun b d => !(testOK F ts f b d (F.K.add a e))) (aff F x (F.K.neg e) h) h (sub F.K tj c)
    (sub_ne F tj c hne) m

theorem sum_c (ts : List R) (f : List R → R) (m : Nat) (x h : List R) (a tj e : R) :
    sumN (fun c => sumN (fun h2 => cntB (rowFailE F ts f x h a tj c e h2) (polysL F.els m)) (polysL F.els m)) F.els ≤
      F.els.length * FAt F ts f m (F.K.add a e) + (polysL F.els m).length * (polysL F.els m).length :=
  sum_t0 F _ _ _ tj (fun c hne => inner_h F ts f m x h a tj c e hne)
    (fun _ => sum_bound _ _ _ (fun _ _ => cnt_le _ _)) F.els F.dist

/-- **Row failures of one node at one column.** -/
theorem row_count (ts : List R) (f : List R → R) (m : Nat) (x h : List R) (a tj : R) :
    sumN (fun e => sumN (fun c => sumN (fun h2 => cntB (rowFailE F ts f x h a tj c e h2) (polysL F.els m))
        (polysL F.els m)) F.els) F.els ≤
      F.els.length * sumN (fun s => FAt F ts f m s) F.els +
        F.els.length * ((polysL F.els m).length * (polysL F.els m).length) := by
  refine Nat.le_trans (sumN_le _ (fun e => F.els.length * FAt F ts f m (F.K.add a e) +
    (polysL F.els m).length * (polysL F.els m).length) (fun e => sum_c F ts f m x h a tj e) F.els) (Nat.le_of_eq ?_)
  rw [sumN_add, sumN_mul, sumN_const]
  have e1 : sumN (fun e => FAt F ts f m (F.K.add a e)) F.els = sumN (fun s => FAt F ts f m s) F.els := by
    rw [← sumN_shift F (fun s => FAt F ts f m s) a]
    exact sumN_congr' _ _ (fun e => by
      show FAt F ts f m (F.K.add a e) = FAt F ts f m (F.K.add e a)
      have q : F.K.add a e = F.K.add e a := by lib_ring
      rw [q]) F.els
  rw [e1, Nat.mul_comm (F.els.length) ((polysL F.els m).length * (polysL F.els m).length)]

end LibAccRowCount

#print axioms LibAccRowCount.inner_h
#print axioms LibAccRowCount.sum_c
#print axioms LibAccRowCount.row_count
