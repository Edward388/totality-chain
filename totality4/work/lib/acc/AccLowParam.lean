/-
  lib/acc/AccLowParam.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3, parameters): the
  hypotheses of low_close from two plain conditions. With n1 = D + 1 test nodes, E field elements, H = E^m points and S
  failing tests (b, h, t0): if 40 n1 ≤ E and 40 n1 S ≤ E H^2, then K = half (E − n1) meets hAK and hT, and hE, hP
  hold. The failures counted per parameter equal S (ft_eq). Result low_close_simple: under these two conditions some
  polynomial P of degree ≤ D in each variable has #{x : f x ≠ P x} · |E|^(m+1) ≤ 2 S.
    half, half_spec, sumN_zero, sumN_swap2, ft_eq, len_chL, lt_of_mul, pow_pos1, arith_T, arith_E, low_close_simple
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLowClose

namespace LibAccLowParam
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccMarkov LibAccAffBij LibAccSZMulti
open LibAccGridVote LibAccRowFail LibAccStrongMaj LibAccVoteCount LibAccLineDecode LibAccGdecPoly LibAccLowClose
open LibAccMultiLine LibAccCntPerm LibAccRowCount

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

theorem half_spec : ∀ n : Nat, 2 * half n ≤ n ∧ n ≤ 2 * half n + 1
  | 0 => ⟨Nat.le_refl 0, Nat.zero_le _⟩
  | 1 => ⟨Nat.zero_le _, Nat.le_refl 1⟩
  | n + 2 => by
    have ih := half_spec n
    show 2 * (half n + 1) ≤ n + 2 ∧ n + 2 ≤ 2 * (half n + 1) + 1
    have q : 2 * (half n + 1) = 2 * half n + 2 := by lib_nat
    rw [q]
    refine ⟨Nat.add_le_add_right ih.1 2, ?_⟩
    have q2 : 2 * half n + 2 + 1 = (2 * half n + 1) + 2 := by lib_nat
    rw [q2]; exact Nat.add_le_add_right ih.2 2

section
variable {X Y : Type}

theorem sumN_zero (ys : List Y) : sumN (fun _ => 0) ys = 0 := by
  rw [LibAccSZMulti.sumN_const, Nat.mul_zero]

theorem sumN_swap2 (G : X → Y → Nat) (ys : List Y) : ∀ xs : List X,
    sumN (fun x => sumN (fun y => G x y) ys) xs = sumN (fun y => sumN (fun x => G x y) xs) ys
  | [] => (sumN_zero ys).symm
  | x :: xs => by
    show sumN (fun y => G x y) ys + sumN (fun x => sumN (fun y => G x y) ys) xs = _
    rw [sumN_swap2 G ys xs, ← LibAccSZMulti.sumN_add]
    rfl

end

theorem lt_of_mul (a b : Nat) (hb : 1 ≤ b) (h : 8 * a ≤ 6 * b) : a < b := by
  match Nat.lt_or_ge a b with
  | Or.inl hl => exact hl
  | Or.inr hg =>
    have h1 : 8 * b ≤ 6 * b := Nat.le_trans (Nat.mul_le_mul_left 8 hg) h
    have h2 : 6 * b + 2 ≤ 8 * b := by
      have q : 8 * b = 6 * b + 2 * b := by lib_nat
      rw [q]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hb) _
    have h3 : 6 * b + 2 ≤ 6 * b + 0 := Nat.le_trans h2 h1
    exact absurd (LibAccVoteCount.le_cancel 2 0 (6 * b) (by
      have q1 : 2 + 6 * b = 6 * b + 2 := Nat.add_comm _ _
      have q2 : 0 + 6 * b = 6 * b + 0 := Nat.add_comm _ _
      rw [q1, q2]; exact h3)) (by decide)

theorem pow_pos1 (E : Nat) (hE : 1 ≤ E) : ∀ m : Nat, 1 ≤ E ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => by
    show 1 ≤ E ^ m * E
    exact Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (pow_pos1 E hE m) hE)

/-- **The arithmetic of hT.** -/
theorem arith_T (n1 E H S K : Nat) (h1 : 40 * n1 ≤ E) (h2 : 40 * n1 * S ≤ E * (H * H)) (hH : 1 ≤ H) (hn : 1 ≤ n1)
    (hK2 : E ≤ n1 + (2 * K + 1)) :
    (n1 * (E * S + E * (H * H)) + n1 * (2 * (E * S + H * E * H))) * (K + 1) +
        E * (n1 * (E * S + E * (H * H)) + n1 * (2 * (E * S + H * E * H))) < (K + 1) * (E * E * (H * H)) := by
  have hBd : n1 * (E * S + E * (H * H)) + n1 * (2 * (E * S + H * E * H)) = 3 * (n1 * E * S) + 3 * (n1 * E * (H * H)) := by
    lib_nat
  rw [hBd]
  have m1 : 40 * (n1 * E * S) ≤ E * (E * (H * H)) := by
    have q : 40 * (n1 * E * S) = E * (40 * n1 * S) := by lib_nat
    rw [q]; exact Nat.mul_le_mul_left E h2
  have m2 : 40 * (n1 * E * (H * H)) ≤ E * (E * (H * H)) := by
    have q : 40 * (n1 * E * (H * H)) = (40 * n1) * (E * (H * H)) := by lib_nat
    rw [q]; exact Nat.mul_le_mul_right _ h1
  have hE1 : 1 ≤ E := Nat.le_trans (Nat.le_trans hn (by
      have q : 40 * n1 = n1 + 39 * n1 := by lib_nat
      rw [q]; exact Nat.le_add_right _ _)) h1
  have hX : 1 ≤ E * (E * (H * H)) := Nat.le_trans (by decide : 1 ≤ 1 * (1 * (1 * 1)))
    (Nat.mul_le_mul hE1 (Nat.mul_le_mul hE1 (Nat.mul_le_mul hH hH)))
  have hXe : E * E * (H * H) = E * (E * (H * H)) := by lib_nat
  rw [hXe]
  generalize E * (E * (H * H)) = X at m1 m2 hX ⊢
  have hn39 : 39 * n1 ≤ 2 * K + 1 := by
    refine LibAccVoteCount.le_cancel _ _ n1 ?_
    have q : 39 * n1 + n1 = 40 * n1 := by lib_nat
    rw [q, Nat.add_comm (2 * K + 1) n1]; exact Nat.le_trans h1 hK2
  have hnK : n1 ≤ 2 * K + 1 := Nat.le_trans (by
      have q : 39 * n1 = n1 + 38 * n1 := by lib_nat
      rw [q]; exact Nat.le_add_right _ _) hn39
  have hKE : K + 1 + E ≤ 5 * (K + 1) := by
    have a : E ≤ (2 * K + 1) + (2 * K + 1) := Nat.le_trans hK2 (Nat.add_le_add_right hnK _)
    have q : 5 * (K + 1) = (K + 1) + ((2 * K + 1) + (2 * K + 1) + 2) := by lib_nat
    rw [q]; exact Nat.add_le_add_left (Nat.le_trans a (Nat.le_add_right _ _)) _
  have m3 : 8 * (5 * (3 * (n1 * E * S) + 3 * (n1 * E * (H * H)))) ≤ 6 * X := by
    have q : 8 * (5 * (3 * (n1 * E * S) + 3 * (n1 * E * (H * H)))) = 3 * (40 * (n1 * E * S)) + 3 * (40 * (n1 * E * (H * H))) := by
      lib_nat
    have q2 : 6 * X = 3 * X + 3 * X := by lib_nat
    rw [q, q2]; exact Nat.add_le_add (Nat.mul_le_mul_left 3 m1) (Nat.mul_le_mul_left 3 m2)
  generalize 3 * (n1 * E * S) + 3 * (n1 * E * (H * H)) = Bd at m3 ⊢
  have h5 : 5 * Bd < X := lt_of_mul _ _ hX m3
  have e1 : Bd * (K + 1) + E * Bd = Bd * (K + 1 + E) := by lib_nat
  have e2 : Bd * (5 * (K + 1)) = (K + 1) * (5 * Bd) := by lib_nat
  rw [e1]
  refine Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left Bd hKE) (Nat.le_of_eq e2)) ?_
  have s1 : (K + 1) * (5 * Bd) + (K + 1) ≤ (K + 1) * X := by
    have q : (K + 1) * (5 * Bd) + (K + 1) = (K + 1) * (5 * Bd + 1) := by lib_nat
    rw [q]; exact Nat.mul_le_mul_left _ h5
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ K)) s1

/-- **The arithmetic of hE.** -/
theorem arith_E (n1 E H S : Nat) (h1 : 40 * n1 ≤ E) (h2 : 40 * n1 * S ≤ E * (H * H)) :
    2 * (n1 * (2 * (E * S + H * E * H))) ≤ H * E * (H * E) := by
  have m1 : 40 * (n1 * E * S) ≤ E * (E * (H * H)) := by
    have q : 40 * (n1 * E * S) = E * (40 * n1 * S) := by lib_nat
    rw [q]; exact Nat.mul_le_mul_left E h2
  have m2 : 40 * (n1 * E * (H * H)) ≤ E * (E * (H * H)) := by
    have q : 40 * (n1 * E * (H * H)) = (40 * n1) * (E * (H * H)) := by lib_nat
    rw [q]; exact Nat.mul_le_mul_right _ h1
  have q3 : H * E * (H * E) = E * (E * (H * H)) := by lib_nat
  rw [q3]
  generalize E * (E * (H * H)) = X at m1 m2 ⊢
  refine LibAccLowClose.mul_cancel 10 _ _ (by decide) ?_
  have q : 10 * (2 * (n1 * (2 * (E * S + H * E * H)))) = 40 * (n1 * E * S) + 40 * (n1 * E * (H * H)) := by lib_nat
  rw [q]
  have q2 : 10 * X = X + (X + 8 * X) := by lib_nat
  rw [q2]
  exact Nat.add_le_add m1 (Nat.le_trans m2 (Nat.le_add_right _ _))

variable {R : Type} (F : FFData R)

/-- The failures counted per parameter are the failing tests. -/
theorem ft_eq (ts : List R) (f : List R → R) (m : Nat) :
    sumN (fun s => FAt F ts f m s) F.els = sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) := by
  rw [LibAccLineDecode.sumN_pairsL]
  exact (sumN_swap2 (fun h s => failB F ts f m h s) F.els (polysL F.els m)).symm

theorem len_chL (m : Nat) :
    (chL F m).length = F.els.length * F.els.length * ((polysL F.els m).length * (polysL F.els m).length) := by
  unfold chL; rw [len_pairsL, len_pairsL, len_pairsL]

/-- **LowClose from two plain conditions.** -/
theorem low_close_simple (D : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (f : List R → R) (m : Nat)
    (h1 : 40 * (D + 1) ≤ F.els.length)
    (h2 : 40 * (D + 1) * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) ≤
      F.els.length * ((polysL F.els m).length * (polysL F.els m).length)) :
    ∃ P : MP R m, DegLe D m P ∧
      cntB (fun x => !(eqF F (f x) (evM F.K m P x))) (polysL F.els m) * (pairsL F.els (polysL F.els m)).length ≤
        2 * sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m)) := by
  have hn1 : 1 ≤ D + 1 := Nat.succ_le_succ (Nat.zero_le D)
  have hE1 : 1 ≤ F.els.length := Nat.le_trans (Nat.le_trans hn1 (by
      have q : 40 * (D + 1) = (D + 1) + 39 * (D + 1) := by lib_nat
      rw [q]; exact Nat.le_add_right _ _)) h1
  have hH : 1 ≤ (polysL F.els m).length := by rw [len_polysL]; exact pow_pos1 _ hE1 m
  match Nat.le.dest (Nat.le_trans (by
      have q : 40 * (D + 1) = (D + 1) + 39 * (D + 1) := by lib_nat
      rw [q]; exact Nat.le_add_right _ _) h1 : D + 1 ≤ F.els.length) with
  | ⟨r, hr⟩ =>
    have hs := half_spec r
    have hK1 : 2 * half r + (D + 1) ≤ F.els.length := by
      rw [← hr, Nat.add_comm (D + 1) r]; exact Nat.add_le_add_right hs.1 _
    have hK2 : F.els.length ≤ (D + 1) + (2 * half r + 1) := by rw [← hr]; exact Nat.add_le_add_left hs.2 _
    have hT := arith_T (D + 1) F.els.length (polysL F.els m).length
      (sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m))) (half r) h1 h2 hH hn1 hK2
    have hE := arith_E (D + 1) F.els.length (polysL F.els m).length
      (sumN (fun p : List R × R => failB F ts f m p.1 p.2) (pairsL F.els (polysL F.els m))) h1 h2
    refine low_close F D (half r) ts hd hn f m ?_ hK1 ?_ ?_
    · unfold Bd
      rw [ft_eq, len_chL, len_pairsL, hn]
      exact hT
    · rw [len_pairsL, hn]; exact hE
    · rw [len_pairsL]; exact Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul hH hE1)

end LibAccLowParam

#print axioms LibAccLowParam.half_spec
#print axioms LibAccLowParam.sumN_zero
#print axioms LibAccLowParam.sumN_swap2
#print axioms LibAccLowParam.lt_of_mul
#print axioms LibAccLowParam.pow_pos1
#print axioms LibAccLowParam.arith_T
#print axioms LibAccLowParam.arith_E
#print axioms LibAccLowParam.ft_eq
#print axioms LibAccLowParam.len_chL
#print axioms LibAccLowParam.low_close_simple
