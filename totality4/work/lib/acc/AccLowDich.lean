/-
  lib/acc/AccLowDich.lean — T46 shared library, P vs NP cell 4 (A3-EW), the low-degree test as a dichotomy: with the
  test choices C = (b, (h, t0)) (|C| = |E|^(2m+1)) and S failing choices, either 40 (D + 1) S ≤ |E| |H|^2, and then
  low_close_simple gives a polynomial P of degree ≤ D in each variable close to the table, or 40 (D + 1) S > |E| |H|^2,
  and then the test repeated k = 40 (D + 1) times accepts at most half of the k-tuples of choices (rep_half_count).
  The case split is by comparing two numbers (Nat.lt_or_ge), no excluded middle.
    choicesL, accT, len_choices, cnt_fail, low_dich
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTestComplete

namespace LibAccLowDich
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccAffBij LibAccSZMulti LibAccMultiLine
open LibAccGridVote LibAccRowFail LibAccMarkov LibAccStrongMaj LibAccLineDecode LibAccLowParam LibAccRepeatBern

variable {R : Type} (F : FFData R)

/-- The test choices (b, (h, t0)). -/
def choicesL (m : Nat) : List (List R × (List R × R)) := pairsL (pairsL F.els (polysL F.els m)) (polysL F.els m)

/-- One run of the test. -/
def accT (ts : List R) (f : List R → R) (c : List R × (List R × R)) : Bool := testOK F ts f c.1 c.2.1 c.2.2

theorem len_choices (m : Nat) :
    (choicesL F m).length = (polysL F.els m).length * ((polysL F.els m).length * F.els.length) := by
  unfold choicesL; rw [len_pairsL, len_pairsL]

theorem cnt_fail (ts : List R) (f : List R → R) (m : Nat) :
    cntB (fun c => !(accT F ts f c)) (choicesL F m) =
      sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) := by
  unfold choicesL
  rw [cnt_pairs]
  exact sum_swap (fun b (p : List R × R) => !(testOK F ts f b p.1 p.2)) (pairsL F.els (polysL F.els m)) (polysL F.els m)

/-- **Close to a low-degree polynomial, or the repeated test rejects half.** -/
theorem low_dich (D : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (f : List R → R) (m : Nat)
    (h1 : 40 * (D + 1) ≤ F.els.length) :
    (∃ P : MP R m, DegLe D m P ∧
      cntB (fun x => !(eqF F (f x) (evM F.K m P x))) (polysL F.els m) * (pairsL F.els (polysL F.els m)).length ≤
        2 * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m))) ∨
    2 * cntB (fun t => allB (accT F ts f) t) (polysL (choicesL F m) (40 * (D + 1))) ≤
      (choicesL F m).length ^ (40 * (D + 1)) := by
  match Nat.lt_or_ge (F.els.length * ((polysL F.els m).length * (polysL F.els m).length))
      (40 * (D + 1) * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m))) with
  | Or.inr h2 => exact Or.inl (low_close_simple F D ts hd hn f m h1 h2)
  | Or.inl hbig =>
    have hE1 : 1 ≤ F.els.length := Nat.le_trans (by
      have q : 40 * (D + 1) = (D + 1) + (39 * D + 39) := by lib_nat
      rw [q]; exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le D)) (Nat.le_add_right _ _)) h1
    have hH : 1 ≤ (polysL F.els m).length := by rw [len_polysL]; exact pow_pos1 _ hE1 m
    refine Or.inr (rep_half_count (accT F ts f) (choicesL F m)
      (sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m))) _ ?_ ?_ ?_)
    · rw [← cnt_fail]; exact cnt_compl (accT F ts f) (choicesL F m)
    · rw [len_choices]
      have q : (polysL F.els m).length * ((polysL F.els m).length * F.els.length) =
          F.els.length * ((polysL F.els m).length * (polysL F.els m).length) := by lib_nat
      rw [q]; exact Nat.le_of_lt hbig
    · rw [len_choices]
      exact Nat.le_trans (by decide : 1 ≤ 1 * (1 * 1)) (Nat.mul_le_mul hH (Nat.mul_le_mul hH hE1))

end LibAccLowDich

#print axioms LibAccLowDich.len_choices
#print axioms LibAccLowDich.cnt_fail
#print axioms LibAccLowDich.low_dich
