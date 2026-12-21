/-
  lib/acc/AccRowFail.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (A), counting the
  row failures of the grid). H is the list of all points of length m, E the field elements, P = pairsL E H the
  (direction, parameter) pairs. For a fixed point y and node t_i, the row test of the grid at (h1, t0, h2, s0) has
  base y + (t_i − t0) h1 − s0 h2 = (y − s0 h2) + (t_i − t0) h1; for t0 ≠ t_i this is an affine bijection in h1, so
  the number of h1 with a failing row test equals the number of failing bases for (h2, s0) (row_inner, by aff_comm and
  cnt_aff). Summing over t0 (one value t0 = t_i counted fully, sum_t0) and over (h2, s0) gives
  row failures ≤ |E| · (all failing tests) + |P| · |H| (row_fail_bound).
    cntB_congr_mem, sumN_le_mem, mem_pairsL_fst, sub_ne, failB, rowBad, row_inner, sum_all_ne, sum_t0, row_fail_bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGridVote

namespace LibAccRowFail
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccMarkov LibAccAffBij LibAccSZMulti LibAccGridVote

section
variable {X : Type}

theorem cntB_congr_mem (c c' : X → Bool) : ∀ l : List X, (∀ x, x ∈ l → c x = c' x) → cntB c l = cntB c' l
  | [], _ => rfl
  | x :: l, h => by
    show (match c x with | true => 1 | false => 0) + cntB c l = (match c' x with | true => 1 | false => 0) + cntB c' l
    rw [h x (List.Mem.head _), cntB_congr_mem c c' l (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumN_le_mem (f g : X → Nat) : ∀ l : List X, (∀ x, x ∈ l → f x ≤ g x) → sumN f l ≤ sumN g l
  | [], _ => Nat.le_refl 0
  | x :: l, h => Nat.add_le_add (h x (List.Mem.head _)) (sumN_le_mem f g l (fun y hy => h y (List.Mem.tail _ hy)))

theorem mem_pairsL_fst {Y : Type} (ys : List Y) (p : X × Y) : ∀ xs : List X, p ∈ pairsL ys xs → p.1 ∈ xs
  | [], h => nomatch h
  | x :: xs, h => by
    match mem_app_inv' p (ys.map (fun y => (x, y))) (pairsL ys xs) h with
    | Or.inl h1 =>
      match LibAccCntPerm.mem_map_inv' (fun y => (x, y)) p ys h1 with
      | ⟨_, _, e⟩ => rw [← e]; exact List.Mem.head _
    | Or.inr h1 => exact List.Mem.tail _ (mem_pairsL_fst ys p xs h1)
where
  mem_app_inv' (q : X × Y) : ∀ l1 l2 : List (X × Y), q ∈ l1 ++ l2 → q ∈ l1 ∨ q ∈ l2
    | [], _, h => Or.inr h
    | _ :: l1, l2, h => by
      cases h with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ h2 => match mem_app_inv' q l1 l2 h2 with
        | Or.inl h3 => exact Or.inl (List.Mem.tail _ h3)
        | Or.inr h3 => exact Or.inr h3

end

variable {R : Type} (F : FFData R)

theorem sub_ne (a b : R) (h : b ≠ a) : sub F.K a b ≠ F.K.zero := fun e => h (by
  have q : a = F.K.add (sub F.K a b) b := by unfold sub; lib_ring
  rw [e] at q
  rw [q]; lib_ring)

/-- Failing bases for direction h and parameter s. -/
def failB (ts : List R) (f : List R → R) (m : Nat) (h : List R) (s : R) : Nat :=
  cntB (fun b => !(testOK F ts f b h s)) (polysL F.els m)

/-- The row test of node ti fails at (h1, t0, h2, s0). -/
def rowBad (ts : List R) (f : List R → R) (y : List R) (ti t0 : R) (h2 : List R) (s0 : R) (h1 : List R) : Bool :=
  !(testOK F ts f (aff F (aff F y (sub F.K ti t0) h1) (F.K.neg s0) h2) h2 s0)

theorem row_inner (ts : List R) (f : List R → R) (m : Nat) (y : List R) (hy : y.length = m) (ti t0 : R) (hne : t0 ≠ ti)
    (h2 : List R) (hh2 : h2 ∈ polysL F.els m) (s0 : R) :
    cntB (rowBad F ts f y ti t0 h2 s0) (polysL F.els m) = failB F ts f m h2 s0 := by
  have l2 : y.length = h2.length := by rw [hy, len_polysL_mem F.els m h2 hh2]
  rw [cntB_congr_mem (rowBad F ts f y ti t0 h2 s0)
    (fun h1 => !(testOK F ts f (aff F (aff F y (F.K.neg s0) h2) (sub F.K ti t0) h1) h2 s0)) _ (fun h1 hh1 => by
      have l1 : y.length = h1.length := by rw [hy, len_polysL_mem F.els m h1 hh1]
      unfold rowBad
      rw [aff_comm F _ _ y h1 h2 l1 l2])]
  exact cnt_aff F (fun b => !(testOK F ts f b h2 s0)) (aff F y (F.K.neg s0) h2) (sub F.K ti t0) (sub_ne F ti t0 hne) m

theorem sum_all_ne (g : R → Nat) (B : Nat) (ti : R) (hg : ∀ t, t ≠ ti → g t = B) :
    ∀ E : List R, (∀ t, t ∈ E → t ≠ ti) → sumN g E = E.length * B
  | [], _ => (Nat.zero_mul _).symm
  | t :: E, h => by
    show g t + sumN g E = (E.length + 1) * B
    rw [hg t (h t (List.Mem.head _)), sum_all_ne g B ti hg E (fun u hu => h u (List.Mem.tail _ hu))]
    generalize E.length = n; lib_nat

include F in
theorem sum_t0 (g : R → Nat) (B C : Nat) (ti : R) (hg : ∀ t, t ≠ ti → g t = B) (hC : ∀ t, g t ≤ C) :
    ∀ E : List R, Dist E → sumN g E ≤ E.length * B + C
  | [], _ => Nat.zero_le _
  | t :: E, ⟨h1, h2⟩ => by
    show g t + sumN g E ≤ (E.length + 1) * B + C
    cases F.dec t ti with
    | isTrue e =>
      rw [sum_all_ne g B ti hg E (fun u hu => by rw [← e]; exact h1 u hu)]
      have := Nat.add_le_add_right (hC t) (E.length * B)
      refine Nat.le_trans this (Nat.le_of_lt_succ (Nat.lt_succ_of_le ?_))
      generalize E.length = n; generalize g t = a
      show C + n * B ≤ (n + 1) * B + C
      have q : (n + 1) * B + C = C + n * B + B := by lib_nat
      rw [q]; exact Nat.le_add_right _ _
    | isFalse hn =>
      rw [hg t hn]
      have ih := sum_t0 g B C ti hg hC E h2
      have := Nat.add_le_add_left ih B
      refine Nat.le_trans this (Nat.le_of_eq ?_)
      generalize E.length = n; lib_nat

/-- **Row failures of the grid.** -/
theorem row_fail_bound (ts : List R) (f : List R → R) (m : Nat) (y : List R) (hy : y.length = m) (ti : R) :
    sumN (fun p : List R × R => sumN (fun t0 => cntB (rowBad F ts f y ti t0 p.1 p.2) (polysL F.els m)) F.els)
        (pairsL F.els (polysL F.els m)) ≤
      F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
        (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length := by
  refine Nat.le_trans (sumN_le_mem _ (fun p : List R × R => F.els.length * failB F ts f m p.1 p.2 + (polysL F.els m).length)
    _ (fun p hp => sum_t0 F _ _ _ ti (fun t0 hne => row_inner F ts f m y hy ti t0 hne p.1
      (mem_pairsL_fst F.els p _ hp) p.2) (fun t0 => cnt_le _ _) F.els F.dist)) (Nat.le_of_eq ?_)
  rw [sumN_add, sumN_mul, sumN_const]

end LibAccRowFail

#print axioms LibAccRowFail.cntB_congr_mem
#print axioms LibAccRowFail.sumN_le_mem
#print axioms LibAccRowFail.mem_pairsL_fst
#print axioms LibAccRowFail.sub_ne
#print axioms LibAccRowFail.row_inner
#print axioms LibAccRowFail.sum_all_ne
#print axioms LibAccRowFail.sum_t0
#print axioms LibAccRowFail.row_fail_bound
