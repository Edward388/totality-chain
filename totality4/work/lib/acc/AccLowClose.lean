/-
  lib/acc/AccLowClose.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (C) and (D)): the
  table f is close to the decoded polynomial. If f y differs from the decoded value gdec y, every (direction,
  parameter) pair whose vote equals gdec y gives a failing test with base y − t0 h (vote_fail), so
  |P| ≤ fails at y + mismatches at y, and |P| · mismatches ≤ Err (dis_bound). Summing over y, and moving the base by
  a translation (cnt_trans), the bad points k satisfy k |P|^2 ≤ |P| SF + k Err with SF the number of failing tests
  (close_count). If 2 Err ≤ |P|^2 then k |P| ≤ 2 SF (close_gdec). With gdec_poly this gives the hand-off statement
  low_close: one polynomial P of degree ≤ D in each variable with #{x : f x ≠ P x} · |E|^(m+1) ≤ 2 · #{failing
  tests (b, h, t0)} (in fractions: bad points / |E|^m ≤ 2 · failing tests / |E|^(2m+1)).
    cnt_mono_mem, sum_bad, sumN_mul_l, cnt_trans, vote_fail, mul_cancel, close_count, close_gdec, low_close
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGdecPoly

namespace LibAccLowClose
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccMarkov LibAccAffBij LibAccSZMulti
open LibAccGridVote LibAccRowFail LibAccStrongMaj LibAccBilin LibAccVoteCount LibAccLineDecode LibAccGdecPoly
open LibAccMultiLine LibAccCntPerm

section
variable {X : Type}

theorem cnt_mono_mem (a b : X → Bool) : ∀ l : List X, (∀ x, x ∈ l → a x = true → b x = true) → cntB a l ≤ cntB b l
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    show LibAccSZMulti.ind (a x) + cntB a l ≤ LibAccSZMulti.ind (b x) + cntB b l
    refine Nat.add_le_add ?_ (cnt_mono_mem a b l (fun y hy => h y (List.Mem.tail _ hy)))
    cases ha : a x with
    | false => exact Nat.zero_le _
    | true => rw [h x (List.Mem.head _) ha]; exact Nat.le_refl _

/-- Summing the bound over the bad points. -/
theorem sum_bad (bad : X → Bool) (g : X → Nat) (A E : Nat) : ∀ l : List X, (∀ y, y ∈ l → bad y = true → A ≤ g y + E) →
    cntB bad l * A ≤ sumN g l + cntB bad l * E
  | [], _ => by show 0 * A ≤ 0 + 0 * E; rw [Nat.zero_mul]; exact Nat.zero_le _
  | y :: l, h => by
    have ih := sum_bad bad g A E l (fun z hz => h z (List.Mem.tail _ hz))
    show (LibAccSZMulti.ind (bad y) + cntB bad l) * A ≤ (g y + sumN g l) + (LibAccSZMulti.ind (bad y) + cntB bad l) * E
    cases hb : bad y with
    | false =>
      show (0 + cntB bad l) * A ≤ (g y + sumN g l) + (0 + cntB bad l) * E
      rw [Nat.zero_add]
      exact Nat.le_trans ih (Nat.add_le_add_right (Nat.le_add_left _ _) _)
    | true =>
      have hy := h y (List.Mem.head _) hb
      show (1 + cntB bad l) * A ≤ (g y + sumN g l) + (1 + cntB bad l) * E
      generalize cntB bad l = k at ih ⊢
      generalize sumN g l = S at ih ⊢
      have e1 : (1 + k) * A = A + k * A := by lib_nat
      have e2 : (g y + S) + (1 + k) * E = (g y + E) + (S + k * E) := by lib_nat
      rw [e1, e2]
      exact Nat.add_le_add hy ih

theorem sumN_mul_l (c : Nat) (g : X → Nat) : ∀ l : List X, sumN (fun y => c * g y) l = c * sumN g l
  | [] => (Nat.mul_zero c).symm
  | y :: l => by
    show c * g y + sumN (fun y => c * g y) l = c * (g y + sumN g l)
    rw [sumN_mul_l c g l, Nat.left_distrib]

end

theorem mul_cancel (p a b : Nat) (hp : 1 ≤ p) (h : p * a ≤ p * b) : a ≤ b := by
  match Nat.lt_or_ge b a with
  | Or.inr hg => exact hg
  | Or.inl hl =>
    have h1 : p * b + p ≤ p * a := by
      have q : p * (b + 1) = p * b + p := by lib_nat
      rw [← q]; exact Nat.mul_le_mul_left p hl
    have h2 : p * b + p ≤ p * b := Nat.le_trans h1 h
    have h3 : p * b + 1 ≤ p * b := Nat.le_trans (Nat.add_le_add_left hp _) h2
    exact absurd h3 (Nat.not_succ_le_self _)

variable {R : Type} (F : FFData R)

/-- Moving the base by a translation. -/
theorem cnt_trans (t : List R → Bool) (c : R) (h : List R) (m : Nat) (hh : h ∈ polysL F.els m) :
    cntB (fun y => t (aff F y c h)) (polysL F.els m) = cntB t (polysL F.els m) :=
  cnt_col_dir F t h c m hh

/-- A vote equal to the decoded value at a bad point is a failing test. -/
theorem vote_fail (ts : List R) (f : List R → R) (m : Nat) (y h : List R) (t0 : R) (hl : y.length = h.length)
    (hbad : eqF F (f y) (gdec F ts f m y) = false)
    (heq : eqF F (gdec F ts f m y) (vote F ts f y h t0) = true) :
    (!(testOK F ts f (aff F y (F.K.neg t0) h) h t0)) = true := by
  cases ht : testOK F ts f (aff F y (F.K.neg t0) h) h t0 with
  | false => rfl
  | true =>
    have e1 := testOK_eq F ts f _ h t0 ht
    have ey : aff F (aff F y (F.K.neg t0) h) t0 h = y := by
      rw [aff_aff F _ _ y h hl, aff_eqc F y h _ F.K.zero (by lib_ring), aff_zero_c F y h hl]
    rw [ey] at e1
    have e2 : f y = gdec F ts f m y := e1.trans (eqF_eq F _ _ heq).symm
    rw [e2, eqF_self] at hbad
    exact nomatch hbad

/-- **Bad points against failing tests.** -/
theorem close_count (ts : List R) (f : List R → R) (m : Nat) :
    cntB (fun y => !(eqF F (f y) (gdec F ts f m y))) (polysL F.els m) *
        ((pairsL F.els (polysL F.els m)).length * (pairsL F.els (polysL F.els m)).length) ≤
      (pairsL F.els (polysL F.els m)).length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
      cntB (fun y => !(eqF F (f y) (gdec F ts f m y))) (polysL F.els m) *
        (ts.length * (2 * (F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
          (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length))) := by
  let P := pairsL F.els (polysL F.els m)
  let H := polysL F.els m
  let fl : List R → List R × R → Bool := fun y p => !(testOK F ts f (aff F y (F.K.neg p.2) p.1) p.1 p.2)
  have hsum : sumN (fun y => P.length * cntB (fl y) P) H =
      P.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) P := by
    rw [sumN_mul_l]
    refine congrArg (P.length * ·) ?_
    rw [sum_swap (fun y p => fl y p) P H]
    refine sumN_congr_mem _ _ P (fun p hp => ?_)
    exact cnt_trans F (fun b => !(testOK F ts f b p.1 p.2)) (F.K.neg p.2) p.1 m (mem_pairsL_fst _ p _ hp)
  rw [← hsum]
  refine sum_bad _ _ _ _ H (fun y hy hb => ?_)
  have hyl : y.length = m := len_polysL_mem F.els m y hy
  have hbad : eqF F (f y) (gdec F ts f m y) = false := by
    cases e : eqF F (f y) (gdec F ts f m y) with
    | false => rfl
    | true => rw [e] at hb; exact nomatch hb
  have c1 := cnt_mono_mem (fun p : List R × R => eqF F (gdec F ts f m y) (vote F ts f y p.1 p.2)) (fl y) P
    (fun p hp he => vote_fail F ts f m y p.1 p.2
      (hyl.trans (len_polysL_mem F.els m p.1 (mem_pairsL_fst _ p _ hp)).symm) hbad he)
  have c2 := cnt_compl (fun p : List R × R => eqF F (gdec F ts f m y) (vote F ts f y p.1 p.2)) P
  have c3 := dis_bound F ts f m y hyl
  generalize cntB (fun p : List R × R => eqF F (gdec F ts f m y) (vote F ts f y p.1 p.2)) P = A at c1 c2
  generalize cntB (fun b : List R × R => !(eqF F (gdec F ts f m y) (vote F ts f y b.1 b.2))) P = B at c2 c3
  generalize cntB (fl y) P = C at c1 ⊢
  generalize ts.length * (2 * (F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) P +
    P.length * (polysL F.els m).length)) = Err at c3 ⊢
  generalize P.length = N at c2 c3 ⊢
  rw [← c2]
  have q : (A + B) * (A + B) = (A + B) * A + (A + B) * B := Nat.left_distrib _ _ _
  rw [q]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ c1) (by rw [c2]; exact c3)

/-- **The table is close to the decoded function.** -/
theorem close_gdec (ts : List R) (f : List R → R) (m : Nat)
    (hE : 2 * (ts.length * (2 * (F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
      (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length))) ≤
      (pairsL F.els (polysL F.els m)).length * (pairsL F.els (polysL F.els m)).length)
    (hP : 1 ≤ (pairsL F.els (polysL F.els m)).length) :
    cntB (fun y => !(eqF F (f y) (gdec F ts f m y))) (polysL F.els m) * (pairsL F.els (polysL F.els m)).length ≤
      2 * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) := by
  have c := close_count F ts f m
  generalize cntB (fun y => !(eqF F (f y) (gdec F ts f m y))) (polysL F.els m) = k at c ⊢
  generalize sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) = SF at c hE ⊢
  generalize ts.length * (2 * (F.els.length * SF + (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length)) = Err at c hE
  generalize (pairsL F.els (polysL F.els m)).length = N at c hE hP ⊢
  have h1 : 2 * (k * (N * N)) ≤ 2 * (N * SF) + k * (N * N) := by
    have q : 2 * (k * (N * N)) ≤ 2 * (N * SF) + k * (2 * Err) := by
      have q2 : 2 * (N * SF + k * Err) = 2 * (N * SF) + k * (2 * Err) := by lib_nat
      rw [← q2]; exact Nat.mul_le_mul_left 2 c
    exact Nat.le_trans q (Nat.add_le_add_left (Nat.mul_le_mul_left k hE) _)
  have h2 : k * (N * N) ≤ 2 * (N * SF) := by
    have q : 2 * (k * (N * N)) = k * (N * N) + k * (N * N) := by lib_nat
    rw [q] at h1
    exact LibAccVoteCount.le_cancel _ _ _ h1
  refine mul_cancel N _ _ hP ?_
  have q1 : N * (k * N) = k * (N * N) := by lib_nat
  have q2 : N * (2 * SF) = 2 * (N * SF) := by lib_nat
  rw [q1, q2]; exact h2

/-- **LowClose: the table is close to one low-degree polynomial.** -/
theorem low_close (D K : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (f : List R → R) (m : Nat)
    (hT : Bd F ts f m * (K + 1) + F.els.length * Bd F ts f m < (K + 1) * (chL F m).length)
    (hAK : 2 * K + (D + 1) ≤ F.els.length)
    (hE : 2 * (ts.length * (2 * (F.els.length * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) +
      (pairsL F.els (polysL F.els m)).length * (polysL F.els m).length))) ≤
      (pairsL F.els (polysL F.els m)).length * (pairsL F.els (polysL F.els m)).length)
    (hP : 1 ≤ (pairsL F.els (polysL F.els m)).length) :
    ∃ P : MP R m, DegLe D m P ∧
      cntB (fun x => !(eqF F (f x) (evM F.K m P x))) (polysL F.els m) * (pairsL F.els (polysL F.els m)).length ≤
        2 * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) :=
  match gdec_poly F D K ts hd hn f m hT hAK with
  | ⟨P, hP', hv⟩ => ⟨P, hP', by
      rw [cntB_congr_mem (fun x => !(eqF F (f x) (evM F.K m P x))) (fun y => !(eqF F (f y) (gdec F ts f m y)))
        (polysL F.els m) (fun x hx => by rw [hv x (len_polysL_mem F.els m x hx)])]
      exact close_gdec F ts f m hE hP⟩

end LibAccLowClose

#print axioms LibAccLowClose.cnt_mono_mem
#print axioms LibAccLowClose.sum_bad
#print axioms LibAccLowClose.sumN_mul_l
#print axioms LibAccLowClose.mul_cancel
#print axioms LibAccLowClose.cnt_trans
#print axioms LibAccLowClose.vote_fail
#print axioms LibAccLowClose.close_count
#print axioms LibAccLowClose.close_gdec
#print axioms LibAccLowClose.low_close
