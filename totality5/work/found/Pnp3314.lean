/-
  T330 piece 3314. found/Pnp3314 -- H67 route (i), MagU piece U3c-6b-1: seeds whose word length grows with the round.
  The hit test of round m (Pnp2644.hitZ m n) compares an m-bit hash with the part of a seed word after its first m n
  bits, so a seed word of round m must have length exactly m n + m (thr_word of Pnp2644 picks words of that length);
  the cutter seedsA of Pnp3285 gives every round the same word length and cannot serve all rounds. seedsB cuts blocks
  whose word length falls by wd after each block: with first word length R K1 and wd = K1 it cuts the blocks of
  encSd g (R + 1) (Pnp3312) back into cList (g 0), ..., cList (g R) when every g m has a words of length m K1
  (seeds_encB), so round m selects cList (g m) (sel_encB). Every entry is a word-list code (seedsB_cl), the list has
  R + |acc| entries (len_seedsB) and the bits have length at most (R + 1) a (R K1) (len_encSdB).
    * mul_split (with Pnp2916.sub_of_add), seedsB, seedsB_cl, len_seedsB, seeds_encB, sel_encB, len_encSdB.
  CIC dependence: none.
-/
import found.Pnp3312
import found.Pnp2916
namespace Found.Pnp3314
set_option autoImplicit false
open Found.Owf37 (tk dp)
open Found.Pnp614 (cList)
open Found.Pnp3108 (revL)
open Found.Pnp3283 (chunkA chunk_cl)
open Found.Pnp3285 (AllCL allCL_cons)
open Found.Pnp3160 (selS)
open Found.Pnp1653 (AllW)
open Found.Pnp464 (len_app)
open Found.Pnp2996 (appG_assoc)
open Found.Pnp3312 (wordsB encSd listUp app_nil' allW_rev len_revL len_words chunk_words fold_rev cApp_nil len_listUp
  sel_up)

theorem mul_split (a R K : Nat) : a * ((R + 1) * K) = a * (R * K) + a * K := by
  rw [Nat.succ_mul, Nat.mul_add]

/-- cut R blocks; the block length falls by Ad and the word length by wd after each block. -/
def seedsB (A Ad w wd a : Nat) : Nat -> List Bool -> List (List Bool) -> List (List Bool)
  | 0, _, acc => acc
  | R + 1, r, acc => seedsB (A - Ad) Ad (w - wd) wd a R (dp A r) (chunkA w a (tk A r) [] :: acc)

theorem seedsB_cl (Ad wd a : Nat) : forall (R A w : Nat) (r : List Bool) (acc : List (List Bool)), AllCL acc ->
    AllCL (seedsB A Ad w wd a R r acc)
  | 0, _, _, _, _, h => h
  | R + 1, A, w, r, acc, h => seedsB_cl Ad wd a R (A - Ad) (w - wd) (dp A r) _ (allCL_cons _ acc (chunk_cl w a (tk A r) []) h)

theorem len_seedsB (Ad wd a : Nat) : forall (R A w : Nat) (r : List Bool) (acc : List (List Bool)),
    (seedsB A Ad w wd a R r acc).length = R + acc.length
  | 0, _, _, _, acc => (Nat.zero_add _).symm
  | R + 1, A, w, r, acc => by
    show (seedsB (A - Ad) Ad (w - wd) wd a R (dp A r) (chunkA w a (tk A r) [] :: acc)).length = R + 1 + acc.length
    rw [len_seedsB Ad wd a R (A - Ad) (w - wd) (dp A r)]
    show R + (acc.length + 1) = R + 1 + acc.length
    rw [Nat.add_comm acc.length 1, Nat.add_assoc]

/-- **the seed bits are cut back into the family, word length m K1 in round m.** -/
theorem seeds_encB (K1 a : Nat) (g : Nat -> List (List Bool)) : forall (R : Nat) (rest : List Bool)
    (acc : List (List Bool)), (forall m, m < R + 1 -> (g m).length = a /\ AllW (m * K1) (g m)) ->
    seedsB (a * (R * K1)) (a * K1) (R * K1) K1 a (R + 1) (encSd g (R + 1) ++ rest) acc = listUp g (R + 1) ++ acc := by
  intro R
  induction R with
  | zero =>
    intro rest acc hg
    have hR := hg 0 (Nat.succ_pos 0)
    have hw : AllW (0 * K1) (revL (g 0)) := allW_rev (0 * K1) (g 0) hR.2
    have hl : (wordsB (revL (g 0))).length = a * (0 * K1) := by
      rw [len_words (0 * K1) (revL (g 0)) hw, len_revL, hR.1]
    show seedsB (a * (0 * K1) - a * K1) (a * K1) (0 * K1 - K1) K1 a 0 (dp (a * (0 * K1)) ((wordsB (revL (g 0)) ++ []) ++ rest))
      (chunkA (0 * K1) a (tk (a * (0 * K1)) ((wordsB (revL (g 0)) ++ []) ++ rest)) [] :: acc) =
        ([] ++ [cList (fun x => x) (g 0)]) ++ acc
    rw [appG_assoc (wordsB (revL (g 0))) [] rest]
    have e1 := Found.Owf331.tk_app_exact (wordsB (revL (g 0))) ([] ++ rest)
    have e2 := Found.Owf331.dp_app_exact (wordsB (revL (g 0))) ([] ++ rest)
    rw [hl] at e1 e2
    rw [e1]
    have hc : chunkA (0 * K1) a (wordsB (revL (g 0))) [] = cList (fun x => x) (g 0) := by
      have e3 := chunk_words (0 * K1) (revL (g 0)) [] [] hw
      rw [app_nil', len_revL, hR.1] at e3
      rw [e3, fold_rev, cApp_nil]
    rw [hc]
    rfl
  | succ R ih =>
    intro rest acc hg
    have hR := hg (R + 1) (Nat.lt_succ_self (R + 1))
    have hw : AllW ((R + 1) * K1) (revL (g (R + 1))) := allW_rev ((R + 1) * K1) (g (R + 1)) hR.2
    have hl : (wordsB (revL (g (R + 1)))).length = a * ((R + 1) * K1) := by
      rw [len_words ((R + 1) * K1) (revL (g (R + 1))) hw, len_revL, hR.1]
    show seedsB (a * ((R + 1) * K1) - a * K1) (a * K1) ((R + 1) * K1 - K1) K1 a (R + 1)
      (dp (a * ((R + 1) * K1)) ((wordsB (revL (g (R + 1))) ++ encSd g (R + 1)) ++ rest))
      (chunkA ((R + 1) * K1) a (tk (a * ((R + 1) * K1)) ((wordsB (revL (g (R + 1))) ++ encSd g (R + 1)) ++ rest)) [] :: acc) =
        (listUp g (R + 1) ++ [cList (fun x => x) (g (R + 1))]) ++ acc
    rw [appG_assoc (wordsB (revL (g (R + 1)))) (encSd g (R + 1)) rest]
    have e1 := Found.Owf331.tk_app_exact (wordsB (revL (g (R + 1)))) (encSd g (R + 1) ++ rest)
    have e2 := Found.Owf331.dp_app_exact (wordsB (revL (g (R + 1)))) (encSd g (R + 1) ++ rest)
    rw [hl] at e1 e2
    rw [e1, e2]
    have hc : chunkA ((R + 1) * K1) a (wordsB (revL (g (R + 1)))) [] = cList (fun x => x) (g (R + 1)) := by
      have e3 := chunk_words ((R + 1) * K1) (revL (g (R + 1))) [] [] hw
      rw [app_nil', len_revL, hR.1] at e3
      rw [e3, fold_rev, cApp_nil]
    have hA : a * ((R + 1) * K1) - a * K1 = a * (R * K1) := by rw [mul_split]; exact Found.Pnp2916.sub_of_add _ _
    have hW : (R + 1) * K1 - K1 = R * K1 := by rw [Nat.succ_mul]; exact Found.Pnp2916.sub_of_add _ _
    rw [hc, hA, hW, ih rest _ (fun m hm => hg m (Nat.lt_succ_of_lt hm)), appG_assoc]
    rfl

/-- **round m of the loop selects the code of g m.** -/
theorem sel_encB (K1 a R : Nat) (g : Nat -> List (List Bool))
    (hg : forall m, m < R + 1 -> (g m).length = a /\ AllW (m * K1) (g m)) (m : Nat) (hm : m < R + 1) :
    selS (seedsB (a * (R * K1)) (a * K1) (R * K1) K1 a (R + 1) (encSd g (R + 1)) []) m = cList (fun x => x) (g m) := by
  have e := seeds_encB K1 a g R [] [] hg
  rw [app_nil', app_nil'] at e
  rw [e]
  have e2 := sel_up g (R + 1) [] m hm
  rw [app_nil'] at e2
  exact e2

theorem len_encSdB (K1 a R : Nat) (g : Nat -> List (List Bool)) : forall j : Nat, j <= R + 1 ->
    (forall m, m < j -> (g m).length = a /\ AllW (m * K1) (g m)) -> (encSd g j).length <= j * (a * (R * K1))
  | 0, _, _ => (Nat.zero_mul (a * (R * K1))).symm ▸ Nat.le_refl 0
  | j + 1, hj, hg => by
    have hR := hg j (Nat.lt_succ_self j)
    show (wordsB (revL (g j)) ++ encSd g j).length <= (j + 1) * (a * (R * K1))
    rw [len_app, len_words (j * K1) (revL (g j)) (allW_rev (j * K1) (g j) hR.2), len_revL, hR.1, Nat.succ_mul,
      Nat.add_comm (j * (a * (R * K1)))]
    have hjR : j <= R := Nat.le_of_lt_succ hj
    exact Nat.add_le_add (Nat.mul_le_mul_left a (Nat.mul_le_mul_right K1 hjR))
      (len_encSdB K1 a R g j (Nat.le_of_lt hj) (fun m hm => hg m (Nat.lt_succ_of_lt hm)))

end Found.Pnp3314

#print axioms Found.Pnp3314.mul_split
#print axioms Found.Pnp3314.seedsB_cl
#print axioms Found.Pnp3314.len_seedsB
#print axioms Found.Pnp3314.seeds_encB
#print axioms Found.Pnp3314.sel_encB
#print axioms Found.Pnp3314.len_encSdB
