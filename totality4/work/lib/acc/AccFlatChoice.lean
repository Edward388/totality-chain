/-
  lib/acc/AccFlatChoice.lean — T46 shared library, P vs NP cell 4 (A3-EW): the fourth block read from flat field points.
  readC d m v reads one test choice (b, (h, t0)) from a flat list v of n = (1 + m) + m field points (b the first m,
  h the next m, t0 the last; d a default), readK reads k choices from n k points. Counting a test over all flat
  lists equals counting it over the choices (cnt_flat1: over choicesL F m), and for the k-fold AND test
  (cnt_flatK, cnt_flat): #{v ∈ E^(n k) : all k read choices pass} = #{k-tuples of choices that all pass}. With window 5's
  Pnp2258.cntB_polysL this turns the fourth-block count into its tsum form.
    tkF, drF, hdF, readC, readK, tkF_app, drF_app, cnt_congr, cnt_sum, cnt_one, cnt_and_c, cnt_flat1, cnt_flatK, cnt_flat
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLowDich
import lib.acc.AccAndHalf
import lib.acc.AccConcatCnt
import lib.acc.AccRepeat

namespace LibAccFlatChoice
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccSZMulti LibAccMarkov LibAccLineDecode
open LibAccLowDich LibAccAndHalf LibAccConcatCnt LibAccRepeat LibAccVoteCount

section
variable {X : Type}

def tkF : Nat → List X → List X
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: tkF n l

def drF : Nat → List X → List X
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => drF n l

def hdF (d : X) : List X → X
  | [] => d
  | a :: _ => a

theorem tkF_app (w : List X) : ∀ u : List X, tkF u.length (u ++ w) = u
  | [] => rfl
  | a :: u => congrArg (List.cons a) (tkF_app w u)

theorem drF_app (w : List X) : ∀ u : List X, drF u.length (u ++ w) = w
  | [] => rfl
  | _ :: u => drF_app w u

theorem cnt_congr (f g : X → Bool) (h : ∀ x, f x = g x) : ∀ l : List X, cntB f l = cntB g l
  | [] => rfl
  | x :: l => by
    show LibAccMarkov.ind (f x) + cntB f l = LibAccMarkov.ind (g x) + cntB g l
    rw [h x, cnt_congr f g h l]

theorem cnt_sum (c : X → Bool) : ∀ l : List X, cntB c l = sumN (fun x => LibAccMarkov.ind (c x)) l
  | [] => rfl
  | x :: l => by
    show LibAccMarkov.ind (c x) + cntB c l = LibAccMarkov.ind (c x) + sumN (fun x => LibAccMarkov.ind (c x)) l
    rw [cnt_sum c l]

theorem cnt_one (c : List X → Bool) (els : List X) : cntB c (polysL els 1) = cntB (fun t => c [t]) els := by
  show cntB c (bindA (polysL els 0) els) = _
  rw [cnt_bindA', cnt_sum]
  apply sumN_congr_mem
  intro t _
  show LibAccMarkov.ind (c [t]) + 0 = LibAccMarkov.ind (c [t])
  exact Nat.add_zero _

theorem cnt_and_c (a : Bool) (g : X → Bool) (l : List X) : cntB (fun w => a && g w) l = LibAccMarkov.ind a * cntB g l := by
  cases a with
  | false =>
    show cntB (fun _ => false) l = 0 * cntB g l
    rw [cnt_false, Nat.zero_mul]
  | true =>
    show cntB (fun w => g w) l = 1 * cntB g l
    rw [Nat.one_mul]

end

variable {R : Type} (F : FFData R)

/-- One test choice (b, (h, t0)) from a flat list of (1 + m) + m points. -/
def readC (d : R) (m : Nat) (v : List R) : List R × (List R × R) :=
  (tkF m v, (tkF m (drF m v), hdF d (drF m (drF m v))))

/-- k test choices from a flat list. -/
def readK (d : R) (m : Nat) : Nat → List R → List (List R × (List R × R))
  | 0, _ => []
  | k + 1, v => readC d m (tkF ((1 + m) + m) v) :: readK d m k (drF ((1 + m) + m) v)

theorem cnt_flat1 (d : R) (m : Nat) (c : List R × (List R × R) → Bool) :
    cntB (fun v => c (readC d m v)) (polysL F.els ((1 + m) + m)) = cntB c (choicesL F m) := by
  unfold choicesL
  rw [cnt_concat, cnt_pairs]
  apply sumN_congr_mem
  intro u hu
  have lu := len_polysL_mem F.els m u hu
  rw [cnt_concat, cnt_pairs]
  apply sumN_congr_mem
  intro h hh
  have lh := len_polysL_mem F.els m h hh
  rw [cnt_one]
  apply cnt_congr
  intro t
  have e1 : tkF m (u ++ (h ++ [t])) = u := by rw [← lu]; exact tkF_app _ u
  have e2 : drF m (u ++ (h ++ [t])) = h ++ [t] := by rw [← lu]; exact drF_app _ u
  have e3 : tkF m (h ++ [t]) = h := by rw [← lh]; exact tkF_app _ h
  have e4 : drF m (h ++ [t]) = [t] := by rw [← lh]; exact drF_app _ h
  show c (tkF m (u ++ (h ++ [t])), (tkF m (drF m (u ++ (h ++ [t]))), hdF d (drF m (drF m (u ++ (h ++ [t])))))) = c (u, (h, t))
  rw [e1, e2, e3, e4]
  rfl

theorem cnt_flatK (d : R) (m : Nat) (acc : List R × (List R × R) → Bool) : ∀ k : Nat,
    cntB (fun v => allB acc (readK d m k v)) (polysL F.els (((1 + m) + m) * k)) =
      cntB (fun v => acc (readC d m v)) (polysL F.els ((1 + m) + m)) ^ k
  | 0 => rfl
  | k + 1 => by
    show cntB (fun v => allB acc (readK d m (k + 1) v)) (polysL F.els (((1 + m) + m) * k + ((1 + m) + m))) = _
    rw [cnt_concat]
    have step : ∀ u, u ∈ polysL F.els ((1 + m) + m) →
        cntB (fun w => allB acc (readK d m (k + 1) (u ++ w))) (polysL F.els (((1 + m) + m) * k)) =
          LibAccMarkov.ind (acc (readC d m u)) * cntB (fun v => allB acc (readK d m k v)) (polysL F.els (((1 + m) + m) * k)) := by
      intro u hu
      have lu := len_polysL_mem F.els ((1 + m) + m) u hu
      rw [← cnt_and_c]
      apply cnt_congr
      intro w
      have e1 : tkF ((1 + m) + m) (u ++ w) = u := by rw [← lu]; exact tkF_app w u
      have e2 : drF ((1 + m) + m) (u ++ w) = w := by rw [← lu]; exact drF_app w u
      show (acc (readC d m (tkF ((1 + m) + m) (u ++ w))) && allB acc (readK d m k (drF ((1 + m) + m) (u ++ w)))) = _
      rw [e1, e2]
    rw [sumN_congr_mem _ _ _ step, LibAccAndHalf.sumN_ind, cnt_flatK d m acc k]
    exact Nat.mul_comm _ _

/-- **The fourth block on flat points counts the k-tuples of choices.** -/
theorem cnt_flat (d : R) (m : Nat) (acc : List R × (List R × R) → Bool) (k : Nat) :
    cntB (fun v => allB acc (readK d m k v)) (polysL F.els (((1 + m) + m) * k)) =
      cntB (fun t => allB acc t) (polysL (choicesL F m) k) := by
  rw [cnt_flatK, rep_count, cnt_flat1]

end LibAccFlatChoice

#print axioms LibAccFlatChoice.tkF_app
#print axioms LibAccFlatChoice.drF_app
#print axioms LibAccFlatChoice.cnt_congr
#print axioms LibAccFlatChoice.cnt_sum
#print axioms LibAccFlatChoice.cnt_one
#print axioms LibAccFlatChoice.cnt_and_c
#print axioms LibAccFlatChoice.cnt_flat1
#print axioms LibAccFlatChoice.cnt_flatK
#print axioms LibAccFlatChoice.cnt_flat
