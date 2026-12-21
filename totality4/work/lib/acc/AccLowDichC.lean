/-
  lib/acc/AccLowDichC.lean — T46 shared library, P vs NP cell 4 (A3-EW), the low-degree dichotomy with a free
  multiplier c ≥ 1: repeat the interpolation test k = c · 40 (D + 1) times. Either the table f is close to a
  polynomial P of degree ≤ D in each variable with c · 20 (D + 1) · #{x : f x ≠ P x} ≤ |E|^m (low_dichB), or the
  k-fold test accepts at most half of the k-tuples of choices. The split compares |E| |H|^2 with k · S (S failing
  choices; Nat.lt_or_ge). With c large this gives the distance bound needed by the oracle bound of window 5
  (B = the count itself, c = 4 (2 + L2 + L3) |ts|). close_cnt turns the two inequalities into the count bound.
    low_dichC, close_cnt, low_dichB
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLowDich

namespace LibAccLowDichC
open DetChain LibRing LibPoly LibKumTower LibAccStrongMaj LibAccRowFail LibAccMajVote LibAccLineFit LibAccSZMulti
open LibAccMultiLine LibAccMarkov LibAccLineDecode LibAccLowParam LibAccLowClose LibAccLowDich LibAccRepeatBern

variable {R : Type} (F : FFData R)

/-- **Dichotomy with multiplier c.** -/
theorem low_dichC (D : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (f : List R → R) (m : Nat)
    (h1 : 40 * (D + 1) ≤ F.els.length) (c : Nat) (hc : 1 ≤ c) :
    (∃ P : MP R m, DegLe D m P ∧
      cntB (fun x => !(eqF F (f x) (evM F.K m P x))) (polysL F.els m) * (pairsL F.els (polysL F.els m)).length ≤
        2 * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) ∧
      c * (40 * (D + 1)) * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) ≤
        F.els.length * ((polysL F.els m).length * (polysL F.els m).length)) ∨
    2 * cntB (fun t => allB (accT F ts f) t) (polysL (choicesL F m) (c * (40 * (D + 1)))) ≤
      (choicesL F m).length ^ (c * (40 * (D + 1))) := by
  match Nat.lt_or_ge (F.els.length * ((polysL F.els m).length * (polysL F.els m).length))
      (c * (40 * (D + 1)) * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m))) with
  | Or.inr h2 =>
    have h2' : 40 * (D + 1) * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) ≤
        F.els.length * ((polysL F.els m).length * (polysL F.els m).length) := by
      refine Nat.le_trans ?_ h2
      have q := Nat.mul_le_mul hc (Nat.le_refl
        (40 * (D + 1) * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m))))
      have e1 : 1 * (40 * (D + 1) * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m))) =
          40 * (D + 1) * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) := Nat.one_mul _
      have e2 : c * (40 * (D + 1) * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m))) =
          c * (40 * (D + 1)) * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) := by
        generalize sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) = s; lib_nat
      rw [e1, e2] at q; exact q
    match low_close_simple F D ts hd hn f m h1 h2' with
    | ⟨P, hP, hcl⟩ => exact Or.inl ⟨P, hP, hcl, h2⟩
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

/-- From cnt · (H E) ≤ 2 S and k S ≤ E H H (k = c · 40 (D + 1)) to c · 20 (D + 1) · cnt ≤ H. -/
theorem close_cnt (cn S E H c D : Nat) (hE : 1 ≤ E) (hH : 1 ≤ H) (ha : cn * (H * E) ≤ 2 * S)
    (hb : c * (40 * (D + 1)) * S ≤ E * (H * H)) : c * (20 * (D + 1)) * cn ≤ H := by
  have s1 := Nat.mul_le_mul (Nat.le_refl (c * (40 * (D + 1)))) ha
  have s2 := Nat.mul_le_mul (Nat.le_refl 2) hb
  have e1 : c * (40 * (D + 1)) * (2 * S) = 2 * (c * (40 * (D + 1)) * S) := by lib_nat
  rw [e1] at s1
  have s := Nat.le_trans s1 s2
  have e2 : c * (40 * (D + 1)) * (cn * (H * E)) = (H * E) * (2 * (c * (20 * (D + 1)) * cn)) := by lib_nat
  have e3 : 2 * (E * (H * H)) = (H * E) * (2 * H) := by lib_nat
  rw [e2, e3] at s
  have hHE : 1 ≤ H * E := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul hH hE)
  have s' := mul_cancel _ _ _ hHE s
  exact mul_cancel 2 _ _ (by decide) s'

/-- **Dichotomy with the count bound.** Close: c · 20 (D + 1) · #{f ≠ P} ≤ |E|^m; or the k-fold test rejects half. -/
theorem low_dichB (D : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (f : List R → R) (m : Nat)
    (h1 : 40 * (D + 1) ≤ F.els.length) (c : Nat) (hc : 1 ≤ c) :
    (∃ P : MP R m, DegLe D m P ∧
      c * (20 * (D + 1)) * cntB (fun x => !(eqF F (f x) (evM F.K m P x))) (polysL F.els m) ≤ F.els.length ^ m) ∨
    2 * cntB (fun t => allB (accT F ts f) t) (polysL (choicesL F m) (c * (40 * (D + 1)))) ≤
      (choicesL F m).length ^ (c * (40 * (D + 1))) := by
  cases low_dichC F D ts hd hn f m h1 c hc with
  | inr h => exact Or.inr h
  | inl h =>
    match h with
    | ⟨P, hP, ha, hb⟩ =>
      have hE1 : 1 ≤ F.els.length := Nat.le_trans (by
        have q : 40 * (D + 1) = (D + 1) + (39 * D + 39) := by lib_nat
        rw [q]; exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le D)) (Nat.le_add_right _ _)) h1
      have hH : 1 ≤ (polysL F.els m).length := by rw [len_polysL]; exact pow_pos1 _ hE1 m
      rw [len_pairsL] at ha
      have r := close_cnt _ _ _ _ c D hE1 hH ha hb
      rw [len_polysL] at r
      exact Or.inl ⟨P, hP, r⟩

end LibAccLowDichC

#print axioms LibAccLowDichC.low_dichC
#print axioms LibAccLowDichC.close_cnt
#print axioms LibAccLowDichC.low_dichB
