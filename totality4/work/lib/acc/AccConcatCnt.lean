/-
  lib/acc/AccConcatCnt.lean — T46 shared library, P vs NP cell 4 (A3-EW), verifier repetition (blocks): the points of
  length L2 + L are the joins u ++ v of a point u of length L and a point v of length L2, so a count over them is a
  double count (cnt_concat; the same for sums, sum_concat). This links k-fold repetition over blocks (rep_count on
  polysL (polysL els L) k) to a flat count over polysL els (k L).
    cnt_consA', sum_consA, cnt_bindA', sum_bindA, cnt_concat, sum_concat
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRepeatBern

namespace LibAccConcatCnt
open LibAccMajVote LibAccLineFit LibAccMarkov LibAccSZMulti LibAccLineDecode

variable {X : Type}

theorem cnt_consA' (c : List X → Bool) (a : X) : ∀ ps : List (List X),
    cntB c (consA a ps) = cntB (fun w => c (a :: w)) ps
  | [] => rfl
  | _ :: ps => congrArg (_ + ·) (cnt_consA' c a ps)

theorem sum_consA (f : List X → Nat) (a : X) : ∀ ps : List (List X),
    sumN f (consA a ps) = sumN (fun w => f (a :: w)) ps
  | [] => rfl
  | _ :: ps => congrArg (_ + ·) (sum_consA f a ps)

theorem cnt_bindA' (c : List X → Bool) (ps : List (List X)) : ∀ els : List X,
    cntB c (bindA ps els) = sumN (fun a => cntB (fun w => c (a :: w)) ps) els
  | [] => rfl
  | a :: els => by
    show cntB c (consA a ps ++ bindA ps els) = _ + _
    rw [cnt_app, cnt_consA', cnt_bindA' c ps els]

theorem sum_bindA (f : List X → Nat) (ps : List (List X)) : ∀ els : List X,
    sumN f (bindA ps els) = sumN (fun a => sumN (fun w => f (a :: w)) ps) els
  | [] => rfl
  | a :: els => by
    show sumN f (consA a ps ++ bindA ps els) = _ + _
    rw [sumN_app, sum_consA, sum_bindA f ps els]

/-- **A count over joined points is a double count.** -/
theorem cnt_concat (els : List X) (L2 : Nat) : ∀ (L : Nat) (c : List X → Bool),
    cntB c (polysL els (L2 + L)) = sumN (fun u => cntB (fun v => c (u ++ v)) (polysL els L2)) (polysL els L)
  | 0, c => (Nat.add_zero _).symm
  | L + 1, c => by
    show cntB c (bindA (polysL els (L2 + L)) els) = sumN _ (bindA (polysL els L) els)
    rw [cnt_bindA', sum_bindA]
    exact sumN_congr' _ _ (fun a => cnt_concat els L2 L (fun w => c (a :: w))) els

/-- **A sum over joined points is a double sum.** -/
theorem sum_concat (els : List X) (L2 : Nat) : ∀ (L : Nat) (f : List X → Nat),
    sumN f (polysL els (L2 + L)) = sumN (fun u => sumN (fun v => f (u ++ v)) (polysL els L2)) (polysL els L)
  | 0, f => (Nat.add_zero _).symm
  | L + 1, f => by
    show sumN f (bindA (polysL els (L2 + L)) els) = sumN _ (bindA (polysL els L) els)
    rw [sum_bindA, sum_bindA]
    exact sumN_congr' _ _ (fun a => sum_concat els L2 L (fun w => f (a :: w))) els

end LibAccConcatCnt

#print axioms LibAccConcatCnt.cnt_consA'
#print axioms LibAccConcatCnt.sum_consA
#print axioms LibAccConcatCnt.cnt_bindA'
#print axioms LibAccConcatCnt.sum_bindA
#print axioms LibAccConcatCnt.cnt_concat
#print axioms LibAccConcatCnt.sum_concat
