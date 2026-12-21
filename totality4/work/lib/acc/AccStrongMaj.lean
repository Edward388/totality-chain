/-
  lib/acc/AccStrongMaj.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (A)): every point
  has a strong plurality vote. P = pairsL E H are the (direction, parameter) pairs, V p = vote at y of p. A quadruple
  count splits into nested sums in two orders (quad_rows, quad_cols). Two votes differ only if some row or column test
  of their grid fails (neq_le, by grid_vote), so the number of ordered pairs of P with different votes is at most the
  sum over the nodes of the row and the column failures, each bounded by row_fail_bound. With plural_of_coll:
  some pair a in P has
    |P| · |P| ≤ |P| · #{b ∈ P : V a = V b} + |ts| · 2 · (|E| · FT + |P| · |H|)   (strong_major),
  FT = all failing tests.
    eqF, quad_rows, quad_cols, sumN_zero_all, ind_le_one, add_eq0, eqF_self, ok_of_bad, neq_le, sum_bound,
    mem_app2, mem_pairs_snd, rows_total, strong_major
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRowFail

namespace LibAccStrongMaj
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccMarkov LibAccAffBij LibAccSZMulti
open LibAccGridSwap LibAccGridVote LibAccRowFail

variable {R : Type} (F : FFData R)

def eqF (a b : R) : Bool := match F.dec a b with
  | isTrue _ => true
  | isFalse _ => false

/-- Quadruple count, inner sums over h1 then t0. -/
theorem quad_rows (c : List R × R → List R × R → Bool) (E : List R) (H : List (List R)) :
    cntB (fun q : (List R × R) × (List R × R) => c q.1 q.2) (pairsL (pairsL E H) (pairsL E H)) =
      sumN (fun p2 => sumN (fun t0 => cntB (fun h1 => c (h1, t0) p2) H) E) (pairsL E H) := by
  rw [cnt_pairs (fun q : (List R × R) × (List R × R) => c q.1 q.2), sum_swap (fun p1 p2 => c p1 p2)]
  exact sumN_congr' _ _ (fun p2 => by
    rw [cnt_pairs (fun p1 : List R × R => c p1 p2), sum_swap (fun h1 t0 => c (h1, t0) p2)]) _

/-- Quadruple count, inner sums over h2 then s0. -/
theorem quad_cols (c : List R × R → List R × R → Bool) (E : List R) (H : List (List R)) :
    cntB (fun q : (List R × R) × (List R × R) => c q.1 q.2) (pairsL (pairsL E H) (pairsL E H)) =
      sumN (fun p1 => sumN (fun s0 => cntB (fun h2 => c p1 (h2, s0)) H) E) (pairsL E H) := by
  rw [cnt_pairs (fun q : (List R × R) × (List R × R) => c q.1 q.2)]
  exact sumN_congr' _ _ (fun p1 => by
    rw [cnt_pairs (fun p2 : List R × R => c p1 p2), sum_swap (fun h2 s0 => c p1 (h2, s0))]) _

theorem add_eq0 : ∀ a b : Nat, a + b = 0 → a = 0 ∧ b = 0
  | 0, 0, _ => ⟨rfl, rfl⟩
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => nomatch h

theorem sumN_zero_all {X : Type} (c : X → Bool) : ∀ l : List X, cntB c l = 0 → ∀ x, x ∈ l → c x = false
  | [], _, _, h => nomatch h
  | x :: l, h0, y, hy => by
    revert h0
    show (match c x with | true => 1 | false => 0) + cntB c l = 0 → c y = false
    cases hx : c x with
    | true => intro h; exact nomatch (add_eq0 1 _ h).1
    | false =>
      intro h
      have h' : cntB c l = 0 := (add_eq0 0 _ h).2
      cases hy with
      | head => exact hx
      | tail _ h2 => exact sumN_zero_all c l h' y h2

/-- **Two votes differ only if some grid test fails.** -/
theorem ind_le_one (b : Bool) : LibAccSZMulti.ind b ≤ 1 := by cases b <;> decide

theorem eqF_self (a : R) : eqF F a a = true := by
  unfold eqF
  cases F.dec a a with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem ok_of_bad (b : Bool) (h : (!b) = false) : b = true := by
  cases b with
  | true => rfl
  | false => exact nomatch h

/-- **Two votes differ only if some grid test fails.** -/
theorem neq_le (ts : List R) (f : List R → R) (m : Nat) (y : List R) (hy : y.length = m) (p1 p2 : List R × R)
    (h1m : p1.1 ∈ polysL F.els m) (h2m : p2.1 ∈ polysL F.els m) :
    LibAccSZMulti.ind (!(eqF F (vote F ts f y p1.1 p1.2) (vote F ts f y p2.1 p2.2))) ≤
      cntB (fun ti => rowBad F ts f y ti p1.2 p2.1 p2.2 p1.1) ts + cntB (fun tj => rowBad F ts f y tj p2.2 p1.1 p1.2 p2.1) ts := by
  have l1 : y.length = p1.1.length := by rw [hy, len_polysL_mem F.els m _ h1m]
  have l2 : y.length = p2.1.length := by rw [hy, len_polysL_mem F.els m _ h2m]
  generalize hS : cntB (fun ti => rowBad F ts f y ti p1.2 p2.1 p2.2 p1.1) ts +
    cntB (fun tj => rowBad F ts f y tj p2.2 p1.1 p1.2 p2.1) ts = S
  match S, hS with
  | n + 1, _ => exact Nat.le_trans (ind_le_one _) (Nat.le_add_left 1 n)
  | 0, hS =>
    have z := add_eq0 _ _ hS
    have e := grid_vote F ts f y p1.1 p2.1 p1.2 p2.2 l1 l2
      (fun ti hi => ok_of_bad _ (sumN_zero_all _ ts z.1 ti hi))
      (fun tj hj => ok_of_bad _ (sumN_zero_all _ ts z.2 tj hj))
    rw [e, eqF_self]
    exact Nat.le_refl 0

theorem sum_bound {X : Type} (g : X → Nat) (B : Nat) : ∀ l : List X, (∀ x, x ∈ l → g x ≤ B) → sumN g l ≤ l.length * B
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    show g x + sumN g l ≤ (l.length + 1) * B
    have := Nat.add_le_add (h x (List.Mem.head _)) (sum_bound g B l (fun y hy => h y (List.Mem.tail _ hy)))
    refine Nat.le_trans this (Nat.le_of_eq ?_)
    generalize l.length = n; lib_nat

theorem mem_app2 {X : Type} (q : X) : ∀ l1 l2 : List X, q ∈ l1 ++ l2 → q ∈ l1 ∨ q ∈ l2
  | [], _, h => Or.inr h
  | _ :: l1, l2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 => match mem_app2 q l1 l2 h2 with
      | Or.inl h3 => exact Or.inl (List.Mem.tail _ h3)
      | Or.inr h3 => exact Or.inr h3

theorem mem_pairs_snd {X Y : Type} (ys : List Y) : ∀ (xs : List X) (q : X × Y), q ∈ pairsL ys xs → q.2 ∈ ys
  | [], _, h => nomatch h
  | x :: xs, q, h => match mem_app2 q (ys.map (fun y => (x, y))) (pairsL ys xs) h with
    | Or.inl h1 => match LibAccCntPerm.mem_map_inv' (fun y => (x, y)) q ys h1 with
      | ⟨y, hy, e⟩ => by rw [← e]; exact hy
    | Or.inr h1 => mem_pairs_snd ys xs q h1

/-- **Ordered pairs with different votes.** -/
theorem rows_total (ts : List R) (f : List R → R) (m : Nat) (y : List R) (hy : y.length = m) :
    cntB (fun q : (List R × R) × (List R × R) => !(eqF F (vote F ts f y q.1.1 q.1.2) (vote F ts f y q.2.1 q.2.2)))
        (pairsL (pairsL F.els (polysL F.els m)) (pairsL F.els (polysL F.els m))) ≤
      ts.length * (2 * (F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
        (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length)) := by
  have hmem : ∀ q : (List R × R) × (List R × R), q ∈ pairsL (pairsL F.els (polysL F.els m)) (pairsL F.els (polysL F.els m)) →
      q.1.1 ∈ polysL F.els m ∧ q.2.1 ∈ polysL F.els m := fun q hq =>
    ⟨mem_pairsL_fst F.els q.1 _ (mem_pairsL_fst _ q _ hq), mem_pairsL_fst F.els q.2 _ (mem_pairs_snd _ _ q hq)⟩
  rw [← sumN_ind]
  refine Nat.le_trans (sumN_le_mem _ (fun q : (List R × R) × (List R × R) =>
      cntB (fun ti => rowBad F ts f y ti q.1.2 q.2.1 q.2.2 q.1.1) ts +
      cntB (fun tj => rowBad F ts f y tj q.2.2 q.1.1 q.1.2 q.2.1) ts) _
    (fun q hq => neq_le F ts f m y hy q.1 q.2 (hmem q hq).1 (hmem q hq).2)) ?_
  rw [sumN_add]
  have e1 := sum_swap (fun q (ti : R) => rowBad F ts f y ti q.1.2 q.2.1 q.2.2 q.1.1) ts
    (pairsL (pairsL F.els (polysL F.els m)) (pairsL F.els (polysL F.els m)))
  have e2 := sum_swap (fun q (tj : R) => rowBad F ts f y tj q.2.2 q.1.1 q.1.2 q.2.1) ts
    (pairsL (pairsL F.els (polysL F.els m)) (pairsL F.els (polysL F.els m)))
  refine Nat.le_trans (Nat.add_le_add (Nat.le_of_eq e1) (Nat.le_of_eq e2)) ?_
  have hr := sum_bound _ _ ts (fun ti _ => Nat.le_trans
    (Nat.le_of_eq (quad_rows (fun p1 p2 => rowBad F ts f y ti p1.2 p2.1 p2.2 p1.1) F.els (polysL F.els m)))
    (row_fail_bound F ts f m y hy ti))
  have hc := sum_bound _ _ ts (fun tj _ => Nat.le_trans
    (Nat.le_of_eq (quad_cols (fun p1 p2 => rowBad F ts f y tj p2.2 p1.1 p1.2 p2.1) F.els (polysL F.els m)))
    (row_fail_bound F ts f m y hy tj))
  refine Nat.le_trans (Nat.add_le_add hr hc) (Nat.le_of_eq ?_)
  generalize F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
    (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length = B
  lib_nat

/-- **Strong plurality at every point.** -/
theorem strong_major (ts : List R) (f : List R → R) (m : Nat) (y : List R) (hy : y.length = m) (a0 : List R × R)
    (h0 : a0 ∈ pairsL F.els (polysL F.els m)) :
    ∃ a, a ∈ pairsL F.els (polysL F.els m) ∧
      (pairsL F.els (polysL F.els m)).length * (pairsL F.els (polysL F.els m)).length ≤
        (pairsL F.els (polysL F.els m)).length *
          cntB (fun b => eqF F (vote F ts f y a.1 a.2) (vote F ts f y b.1 b.2)) (pairsL F.els (polysL F.els m)) +
        ts.length * (2 * (F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
          (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length)) := by
  letI : DecidableEq R := F.dec
  let V : List R × R → R := fun p => vote F ts f y p.1 p.2
  have hde : ∀ u v : R, decide (u = v) = eqF F u v := fun u v => by
    unfold eqF
    cases F.dec u v with
    | isTrue e => exact decide_eq_true e
    | isFalse e => exact decide_eq_false e
  match plural_of_coll V a0 _ h0 with
  | ⟨a, ha, hcoll⟩ =>
    refine ⟨a, ha, ?_⟩
    have hc := cnt_compl (fun q : (List R × R) × (List R × R) => eqF F (V q.1) (V q.2))
      (pairsL (pairsL F.els (polysL F.els m)) (pairsL F.els (polysL F.els m)))
    rw [len_pairsL] at hc
    have e1 : coll V (pairsL F.els (polysL F.els m)) =
        cntB (fun q : (List R × R) × (List R × R) => eqF F (V q.1) (V q.2))
          (pairsL (pairsL F.els (polysL F.els m)) (pairsL F.els (polysL F.els m))) :=
      cntB_congr _ _ (fun q => hde _ _) _
    have e2 : cntB (fun b => decide (V a = V b)) (pairsL F.els (polysL F.els m)) =
        cntB (fun b => eqF F (V a) (V b)) (pairsL F.els (polysL F.els m)) := cntB_congr _ _ (fun b => hde _ _) _
    rw [e1, e2] at hcoll
    have hn := rows_total F ts f m y hy
    rw [← hc]
    exact Nat.add_le_add hcoll hn

end LibAccStrongMaj

#print axioms LibAccStrongMaj.quad_rows
#print axioms LibAccStrongMaj.quad_cols
#print axioms LibAccStrongMaj.sumN_zero_all
#print axioms LibAccStrongMaj.ind_le_one
#print axioms LibAccStrongMaj.add_eq0
#print axioms LibAccStrongMaj.eqF_self
#print axioms LibAccStrongMaj.ok_of_bad
#print axioms LibAccStrongMaj.neq_le
#print axioms LibAccStrongMaj.sum_bound
#print axioms LibAccStrongMaj.mem_app2
#print axioms LibAccStrongMaj.mem_pairs_snd
#print axioms LibAccStrongMaj.rows_total
#print axioms LibAccStrongMaj.strong_major
