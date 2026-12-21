/-
  lib/acc/AccVoteCount.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (B), the decoded
  function and its vote mismatches): the decoded value gdec y is the vote of the (direction, parameter) pair with the
  most agreeing votes (maxBy, bestA). By strong_major, at every point y of length m the number of pairs whose vote
  differs from gdec y, times |P|, is at most Err = |ts| · 2 · (|E| · FT + |P| · |H|) (dis_bound). On the shifted grid,
  the column direction h1 + a' h2 is uniform over h1 (cnt_col_dir), so the vote mismatches at y over all
  (h1, h2, c, e) number |E| · |H| times the mismatching pairs (vote_count).
    maxBy, maxBy_ge, maxBy_ge_mem, mem_app_l2, mem_app_r2, mem_pairsL, zv, len_zv, bestA, gdec, le_cancel, dis_bound, sumN_congr_mem,
    vote_count
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRowCount

namespace LibAccVoteCount
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccMarkov LibAccAffBij LibAccSZMulti
open LibAccGridVote LibAccRowFail LibAccStrongMaj LibAccBilin

section
variable {X : Type}

/-- The element with the largest f, starting from best. -/
def maxBy (f : X → Nat) (best : X) : List X → X
  | [] => best
  | x :: l => match Nat.blt (f best) (f x) with
    | true => maxBy f x l
    | false => maxBy f best l

theorem maxBy_ge (f : X → Nat) : ∀ (best : X) (l : List X), f best ≤ f (maxBy f best l)
  | _, [] => Nat.le_refl _
  | best, x :: l => by
    show f best ≤ f (match Nat.blt (f best) (f x) with | true => maxBy f x l | false => maxBy f best l)
    cases h : Nat.blt (f best) (f x) with
    | true => exact Nat.le_trans (Nat.le_of_lt (Nat.le_of_ble_eq_true h)) (maxBy_ge f x l)
    | false => exact maxBy_ge f best l

theorem maxBy_ge_mem (f : X → Nat) : ∀ (best : X) (l : List X) (y : X), y ∈ l → f y ≤ f (maxBy f best l)
  | _, [], _, h => nomatch h
  | best, x :: l, y, hy => by
    show f y ≤ f (match Nat.blt (f best) (f x) with | true => maxBy f x l | false => maxBy f best l)
    cases h : Nat.blt (f best) (f x) with
    | true =>
      cases hy with
      | head => exact maxBy_ge f _ l
      | tail _ h2 => exact maxBy_ge_mem f x l y h2
    | false =>
      cases hy with
      | head =>
        refine Nat.le_trans ?_ (maxBy_ge f best l)
        match Nat.lt_or_ge (f best) (f x) with
        | Or.inl hl =>
          have h1 : Nat.ble (f best + 1) (f x) = true := Nat.ble_eq_true_of_le hl
          have h2 : Nat.ble (f best + 1) (f x) = false := h
          rw [h1] at h2; exact nomatch h2
        | Or.inr hg => exact hg
      | tail _ h2 => exact maxBy_ge_mem f best l y h2

theorem mem_app_l2 (q : X) : ∀ l1 l2 : List X, q ∈ l1 → q ∈ l1 ++ l2
  | [], _, h => nomatch h
  | _ :: l1, l2, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_app_l2 q l1 l2 h2)

theorem mem_app_r2 (q : X) : ∀ l1 l2 : List X, q ∈ l2 → q ∈ l1 ++ l2
  | [], _, h => h
  | _ :: l1, l2, h => List.Mem.tail _ (mem_app_r2 q l1 l2 h)

theorem mem_pairsL {Y : Type} (x : X) (y : Y) (ys : List Y) (hy : y ∈ ys) : ∀ xs : List X, x ∈ xs → (x, y) ∈ pairsL ys xs
  | [], h => nomatch h
  | z :: xs, h => by
    show (x, y) ∈ ys.map (fun y => (z, y)) ++ pairsL ys xs
    cases h with
    | head => exact mem_app_l2 _ _ _ (LibAccCntPerm.mem_map_of (fun y => (x, y)) y ys hy)
    | tail _ h2 => exact mem_app_r2 _ _ _ (mem_pairsL x y ys hy xs h2)

theorem le_cancel (a b : Nat) : ∀ c : Nat, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => le_cancel a b c (Nat.le_of_succ_le_succ h)

theorem sumN_congr_mem (f g : X → Nat) : ∀ l : List X, (∀ x, x ∈ l → f x = g x) → sumN f l = sumN g l
  | [], _ => rfl
  | x :: l, h => by
    show f x + sumN f l = g x + sumN g l
    rw [h x (List.Mem.head _), sumN_congr_mem f g l (fun y hy => h y (List.Mem.tail _ hy))]

end

variable {R : Type} (F : FFData R)

/-- The zero point of length m. -/
def zv : Nat → List R
  | 0 => []
  | m + 1 => F.K.zero :: zv m

theorem len_zv : ∀ m : Nat, (zv F m).length = m
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (len_zv m)

/-- The pair with the most agreeing votes at y. -/
def bestA (ts : List R) (f : List R → R) (m : Nat) (y : List R) : List R × R :=
  maxBy (fun a => cntB (fun b => eqF F (vote F ts f y a.1 a.2) (vote F ts f y b.1 b.2)) (pairsL F.els (polysL F.els m)))
    (zv F m, F.K.zero) (pairsL F.els (polysL F.els m))

/-- The decoded function. -/
def gdec (ts : List R) (f : List R → R) (m : Nat) (y : List R) : R :=
  vote F ts f y (bestA F ts f m y).1 (bestA F ts f m y).2

/-- **Few pairs vote against the decoded value.** -/
theorem dis_bound (ts : List R) (f : List R → R) (m : Nat) (y : List R) (hy : y.length = m) :
    (pairsL F.els (polysL F.els m)).length *
        cntB (fun b => !(eqF F (gdec F ts f m y) (vote F ts f y b.1 b.2))) (pairsL F.els (polysL F.els m)) ≤
      ts.length * (2 * (F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
        (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length)) := by
  have h0 : (zv F m, F.K.zero) ∈ pairsL F.els (polysL F.els m) := by
    refine mem_pairsL _ _ _ (F.comp _) _ ?_
    have h := all_mem F (zv F m)
    rw [len_zv] at h; exact h
  match strong_major F ts f m y hy _ h0 with
  | ⟨a, ha, hs⟩ =>
    let P := pairsL F.els (polysL F.els m)
    let ag : List R × R → Nat := fun a => cntB (fun b => eqF F (vote F ts f y a.1 a.2) (vote F ts f y b.1 b.2)) P
    have hge : ag a ≤ ag (bestA F ts f m y) := maxBy_ge_mem ag _ P a ha
    have hc := cnt_compl (fun b => eqF F (gdec F ts f m y) (vote F ts f y b.1 b.2)) P
    generalize ts.length * (2 * (F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) P +
      P.length * (polysL F.els m).length)) = Err at hs ⊢
    have h1 : P.length * P.length ≤ P.length * ag (bestA F ts f m y) + Err :=
      Nat.le_trans hs (Nat.add_le_add_right (Nat.mul_le_mul_left _ hge) Err)
    have h2 : P.length * cntB (fun b => !(eqF F (gdec F ts f m y) (vote F ts f y b.1 b.2))) P +
        P.length * ag (bestA F ts f m y) ≤ Err + P.length * ag (bestA F ts f m y) := by
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h1 (Nat.le_of_eq (Nat.add_comm _ _)))
      show _ = P.length * P.length
      have e : ag (bestA F ts f m y) = cntB (fun b => eqF F (gdec F ts f m y) (vote F ts f y b.1 b.2)) P := rfl
      rw [e, ← Nat.left_distrib, Nat.add_comm, hc]
    exact le_cancel _ _ _ h2

/-- **Vote mismatches at a column point over the shifted grid choices.** -/
theorem vote_count (ts : List R) (f : List R → R) (m : Nat) (y : List R) (a : R) :
    sumN (fun e => sumN (fun c => sumN (fun h2 => cntB (fun h1 =>
        !(eqF F (gdec F ts f m y) (vote F ts f y (aff F h1 (F.K.add a e) h2) c))) (polysL F.els m))
        (polysL F.els m)) F.els) F.els =
      F.els.length * ((polysL F.els m).length *
        cntB (fun b => !(eqF F (gdec F ts f m y) (vote F ts f y b.1 b.2))) (pairsL F.els (polysL F.els m))) := by
  have inner : ∀ e c, sumN (fun h2 => cntB (fun h1 =>
      !(eqF F (gdec F ts f m y) (vote F ts f y (aff F h1 (F.K.add a e) h2) c))) (polysL F.els m)) (polysL F.els m) =
      (polysL F.els m).length * cntB (fun d => !(eqF F (gdec F ts f m y) (vote F ts f y d c))) (polysL F.els m) :=
    fun e c => by
      rw [sumN_congr_mem _ (fun _ => cntB (fun d => !(eqF F (gdec F ts f m y) (vote F ts f y d c))) (polysL F.els m))
        _ (fun h2 hh2 => cnt_col_dir F (fun d => !(eqF F (gdec F ts f m y) (vote F ts f y d c))) h2 (F.K.add a e) m hh2),
        sumN_const]
  rw [sumN_congr' _ _ (fun e => sumN_congr' _ _ (fun c => inner e c) F.els) F.els, sumN_const, sumN_mul]
  rw [cnt_pairs (fun b : List R × R => !(eqF F (gdec F ts f m y) (vote F ts f y b.1 b.2))),
    sum_swap (fun d c => !(eqF F (gdec F ts f m y) (vote F ts f y d c)))]

end LibAccVoteCount

#print axioms LibAccVoteCount.maxBy_ge
#print axioms LibAccVoteCount.maxBy_ge_mem
#print axioms LibAccVoteCount.mem_app_l2
#print axioms LibAccVoteCount.mem_app_r2
#print axioms LibAccVoteCount.mem_pairsL
#print axioms LibAccVoteCount.le_cancel
#print axioms LibAccVoteCount.sumN_congr_mem
#print axioms LibAccVoteCount.len_zv
#print axioms LibAccVoteCount.dis_bound
#print axioms LibAccVoteCount.vote_count
