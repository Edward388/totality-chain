/-
  ym/BallNum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8i): the size of the displacements and the ratio of the
  volumes, without a loss of a power of the coupling for each link.
    sq_ex    a natural number w with X ≤ w² ≤ 4 X
    cost     for θ = 1/w with 640 S T ≤ w² the second difference is at most 1/(32 T)
    ball     q = 4 w²/(4 w² + 1): 4 ≤ (4 + θ²) q and 14 q^(16 w²) ≤ 1, the hypotheses of BallMass.ball_lo
    rat      24 (2 k₀ + 1)³ ≤ R² (M + 1)(M + 2)(M + 3) (2 ρ)³ for 2 ρ = 1/P, (2 k₀ + 1) P ≤ Y (M + 1) and R = 5 Y²
  In ym/BoxNum θ = 1/(26 z) with z ≥ S, which costs a power of S for each link; here 1/θ² is of the order S T.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxNum
import ym.BoxGood

namespace BallNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep
open SU2Char (cN)
open CellPick (cn_nn cn_le)
open BoxNum (byN c1 cpos)
open SlicePath (s1b s1b_f)

/-! ## the root -/

theorem sq_ex : ∀ X, 1 ≤ X → ∃ w, 1 ≤ w ∧ X ≤ w * w ∧ w * w ≤ 4 * X
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => ⟨1, Nat.le_refl 1, Nat.le_refl 1, by decide⟩
  | X + 2, _ => by
    obtain ⟨w, w1, h1, h2⟩ := sq_ex (X + 1) (Nat.succ_le_succ (Nat.zero_le X))
    cases Nat.lt_or_ge (w * w) (X + 2) with
    | inr g => exact ⟨w, w1, g, Nat.le_trans h2 (Nat.mul_le_mul_left 4 (Nat.le_succ _))⟩
    | inl g =>
      have e : w * w ≤ X + 1 := Nat.le_of_lt_succ g
      have ww : w ≤ w * w := Nat.le_mul_of_pos_right w w1
      refine ⟨w + 1, Nat.le_trans w1 (Nat.le_succ w), ?_, ?_⟩
      · refine Nat.le_trans (Nat.succ_le_succ h1) ?_
        exact Nat.le_trans (Nat.le_add_right (w * w + 1) (w + w)) (Nat.le_of_eq (by lib_nat))
      · have o : 1 ≤ w * w := Nat.mul_le_mul w1 w1
        have s1 : (w + 1) * (w + 1) = w * w + (w + w + 1) := by lib_nat
        rw [s1]
        refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add ww ww) o) (w * w)) ?_
        refine Nat.le_trans (Nat.le_of_eq (show w * w + (w * w + w * w + w * w) = 4 * (w * w) by
          generalize w * w = x
          lib_nat)) (Nat.mul_le_mul_left 4 (Nat.le_trans e (Nat.le_succ _)))

/-! ## the displacement -/

section
variable (w : Nat) (w1 : 1 ≤ w) (θ : Q) (θ0 : ratO.le ratR.zero θ) (hθ : ratR.mul (cN ratR w) θ = ratR.one)

include hθ in
theorem ww : ratR.mul (cN ratR (w * w)) (ratR.mul θ θ) = ratR.one := by
  rw [SU2CharExp.cN_mul ratR w w]
  have e : ratR.mul (ratR.mul (cN ratR w) (cN ratR w)) (ratR.mul θ θ) = ratR.mul (ratR.mul (cN ratR w) θ) (ratR.mul (cN ratR w) θ) := by
    generalize cN ratR w = x
    lib_ring
  rw [e, hθ, ratR.one_mul]

include hθ in
/-- the identity is near the identity -/
theorem near : s1b θ (qo ratR) = true := by
  cases h : s1b θ (qo ratR) with
  | true => rfl
  | false =>
    have a := s1b_f θ _ h
    have b := ratO.mul_le_mul_right _ _ (cN ratR (w * w)) a (cn_nn _)
    have e1 : ratR.mul (ratR.mul (ratR.mul θ θ) (ratR.add ratR.one (qo ratR).w)) (cN ratR (w * w)) = ratR.add ratR.one ratR.one := by
      have e : ratR.mul (ratR.mul (ratR.mul θ θ) (ratR.add ratR.one ratR.one)) (cN ratR (w * w)) = ratR.mul (ratR.mul (cN ratR (w * w)) (ratR.mul θ θ)) (ratR.add ratR.one ratR.one) := by
        generalize cN ratR (w * w) = x
        lib_ring
      exact e.trans (by rw [ww w θ hθ, ratR.one_mul])
    have e2 : ratR.mul (ratR.mul (cN ratR 4) (ratR.add ratR.one (ratR.neg (qo ratR).w))) (cN ratR (w * w)) = ratR.zero := by
      show ratR.mul (ratR.mul (cN ratR 4) (ratR.add ratR.one (ratR.neg ratR.one))) (cN ratR (w * w)) = ratR.zero
      generalize cN ratR (w * w) = x
      generalize cN ratR 4 = y
      lib_ring
    rw [e1, e2] at b
    have p : ratO.le ratR.one ratR.zero := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ one_nn (by lib_ring)) b
    exact absurd (ratO.le_antisymm _ _ p one_nn) HaarGenS.one_ne

include w1 hθ in
/-- **the second difference** -/
theorem cost (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (a0 : ratO.le ratR.zero a) (S T : Nat) (T1 : 1 ≤ T) (hS : ratO.le (Mx a b L P) (cN ratR S))
    (h : 640 * (S * T) ≤ w * w) (c : Q) (hc : ratR.mul (cN ratR (32 * T)) c = ratR.one) :
    ratO.le (FlatStep.cs ratR a b (ratR.mul θ θ) θ L.length P.length) c := by
  refine ratO.le_trans _ _ _ (BoxNum.cs20 a b L P a0 θ) ?_
  refine ratO.le_trans _ (ratR.mul (cN ratR 20) (ratR.mul (cN ratR S) (ratR.mul θ θ))) _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cn_nn 20) (TwistGap.sq0 ratR ratO θ)) (to_sub ratR ratO _ _ hS)) (by
    generalize cN ratR 20 = x1
    generalize cN ratR S = x2
    generalize Mx a b L P = x3
    lib_ring)) ?_
  refine byN (w * w * (32 * T)) (Nat.mul_le_mul (Nat.mul_le_mul w1 w1) (Nat.mul_le_mul (show 1 ≤ 32 by decide) T1)) _ _ ?_
  have g : 20 * S * (32 * T) ≤ w * w := Nat.le_trans (Nat.le_of_eq (by
    show 20 * S * (32 * T) = 20 * 32 * (S * T)
    generalize (32 : Nat) = d
    generalize (20 : Nat) = d'
    lib_nat)) h
  have g' := cn_le _ _ g
  rw [SU2CharExp.cN_mul ratR (20 * S), SU2CharExp.cN_mul ratR 20 S] at g'
  rw [SU2CharExp.cN_mul ratR (w * w) (32 * T)]
  have e1 : ratR.mul (ratR.mul (cN ratR (w * w)) (cN ratR (32 * T))) (ratR.mul (cN ratR 20) (ratR.mul (cN ratR S) (ratR.mul θ θ))) =
      ratR.mul (ratR.mul (ratR.mul (cN ratR 20) (cN ratR S)) (cN ratR (32 * T))) (ratR.mul (cN ratR (w * w)) (ratR.mul θ θ)) := by
    generalize cN ratR (w * w) = x1
    generalize cN ratR (32 * T) = x2
    generalize cN ratR 20 = x3
    generalize cN ratR S = x4
    lib_ring
  have e2 : ratR.mul (ratR.mul (cN ratR (w * w)) (cN ratR (32 * T))) c = cN ratR (w * w) := by
    rw [ratR.mul_assoc, hc, ratR.mul_comm, ratR.one_mul]
  rw [e1, e2, ww w θ hθ, ratR.mul_comm _ ratR.one, ratR.one_mul]
  exact g'

/-! ## the ball -/

include w1 hθ in
/-- **the numbers of the ball** -/
theorem ball : ∃ q, ratO.le ratR.zero q ∧ ratO.le (cN ratR 4) (ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) q) ∧
    ratO.le (ratR.mul (cN ratR 14) (PolyCut.pw ratR q (4 * (w * w) * 4))) ratR.one := by
  have o : 1 ≤ 4 * (w * w) := Nat.mul_le_mul (show 1 ≤ 4 by decide) (Nat.mul_le_mul w1 w1)
  obtain ⟨m, hm⟩ := ConcHalf.le_ex 1 (4 * (w * w)) o
  have hu : m + 1 = 4 * (w * w) := (Nat.add_comm m 1).trans hm.symm
  obtain ⟨p, p0, hp⟩ := SideBg.inv_ex (m + 1 + 1) (Nat.succ_pos _)
  have hq : ratR.mul (cN ratR (m + 1 + 1)) (ratR.mul (cN ratR (m + 1)) p) = ratR.mul ratR.one (cN ratR (m + 1)) := by
    have e : ratR.mul (cN ratR (m + 1 + 1)) (ratR.mul (cN ratR (m + 1)) p) = ratR.mul (ratR.mul (cN ratR (m + 1 + 1)) p) (cN ratR (m + 1)) := by
      generalize cN ratR (m + 1 + 1) = x1
      generalize cN ratR (m + 1) = x2
      lib_ring
    rw [e, hp]
  refine ⟨ratR.mul (cN ratR (m + 1)) p, ratO.mul_nonneg _ _ (cn_nn _) p0, ?_, ?_⟩
  · have e : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) (cN ratR (m + 1)) = ratR.mul (cN ratR 4) (cN ratR (m + 1 + 1)) := by
      show _ = ratR.mul (cN ratR 4) (ratR.add ratR.one (cN ratR (m + 1)))
      rw [hu, SU2CharExp.cN_mul ratR 4 (w * w)]
      have f : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) (ratR.mul (cN ratR 4) (cN ratR (w * w))) =
          ratR.mul (cN ratR 4) (ratR.add (ratR.mul (cN ratR (w * w)) (ratR.mul θ θ)) (ratR.mul (cN ratR 4) (cN ratR (w * w)))) := by
        generalize cN ratR (w * w) = x
        generalize cN ratR 4 = y
        lib_ring
      rw [f, ww w θ hθ]
    refine R2aAbs.leq ratR ratO _ _ ?_
    have e2 : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) (ratR.mul (cN ratR (m + 1)) p) = ratR.mul (ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) (cN ratR (m + 1))) p := by
      generalize cN ratR (m + 1) = x
      generalize cN ratR 4 = y
      lib_ring
    rw [e2, e, ratR.mul_assoc, hp, ratR.mul_comm, ratR.one_mul]
  · have i := BoxNum.pwq _ _ _ _ hq ((m + 1) * 4)
    rw [BoxNum.pwn, BoxNum.pwn] at i
    have one : ∀ n, HaarChi.pw ratR.one n = ratR.one := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (ratR.one_mul _).trans ih
    have sm : ∀ (x : Q) n, PolyCut.pw ratR x n = HaarChi.pw x n := fun x n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        show ratR.mul x (PolyCut.pw ratR x n) = ratR.mul x (HaarChi.pw x n)
        rw [ih]
    rw [one, ratR.one_mul] at i
    rw [← hu, sm]
    refine byN ((m + 1 + 1) ^ ((m + 1) * 4)) (BoxNum.ge1 _ (Nat.succ_le_succ (Nat.zero_le _)) _) _ _ ?_
    have d := cn_le _ _ (BoxNum.dblj m 4)
    rw [SU2CharExp.cN_mul ratR (2 ^ 4)] at d
    have e : ratR.mul (cN ratR ((m + 1 + 1) ^ ((m + 1) * 4))) (ratR.mul (cN ratR 14) (HaarChi.pw (ratR.mul (cN ratR (m + 1)) p) ((m + 1) * 4))) =
        ratR.mul (cN ratR 14) (cN ratR ((m + 1) ^ ((m + 1) * 4))) := by
      rw [← i]
      generalize cN ratR ((m + 1 + 1) ^ ((m + 1) * 4)) = x1
      generalize cN ratR 14 = x2
      generalize HaarChi.pw (ratR.mul (cN ratR (m + 1)) p) ((m + 1) * 4) = x3
      lib_ring
    rw [e, ratR.mul_comm _ ratR.one, ratR.one_mul]
    exact ratO.le_trans _ _ _ (ratO.mul_le_mul_right _ _ _ (cn_le 14 (2 ^ 4) (by decide)) (cn_nn _)) d
end

/-! ## the ratio -/

theorem natr (K P Y M : Nat) (Y1 : 1 ≤ Y) (h : K * P ≤ Y * (M + 1)) :
    24 * (K * (K * K)) * (P * (P * P)) ≤ 5 * (Y * Y) * (5 * (Y * Y)) * ((M + 3) * ((M + 2) * (M + 1))) := by
  have c := Nat.mul_le_mul h (Nat.mul_le_mul h h)
  have e1 : 24 * (K * (K * K)) * (P * (P * P)) = 24 * (K * P * (K * P * (K * P))) := by
    generalize (24 : Nat) = d
    lib_nat
  have m3 : (M + 1) * ((M + 1) * (M + 1)) ≤ (M + 3) * ((M + 2) * (M + 1)) :=
    Nat.mul_le_mul (Nat.add_le_add_left (show 1 ≤ 3 by decide) M) (Nat.mul_le_mul_right _ (Nat.add_le_add_left (show 1 ≤ 2 by decide) M))
  have y3 : 24 * (Y * (Y * Y)) ≤ 5 * (Y * Y) * (5 * (Y * Y)) := by
    refine Nat.le_trans (Nat.mul_le_mul (show 24 ≤ 5 * 5 by decide) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ Y1))) (Nat.le_of_eq ?_)
    generalize (5 : Nat) = d
    lib_nat
  rw [e1]
  refine Nat.le_trans (Nat.mul_le_mul_left 24 c) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul y3 m3))
  generalize M + 1 = z
  generalize (24 : Nat) = d
  lib_nat

/-- **the ratio of the volumes with a natural number R** -/
theorem rat (K P Y M : Nat) (P1 : 1 ≤ P) (Y1 : 1 ≤ Y) (h : K * P ≤ Y * (M + 1)) (p : Q) (hp : ratR.mul (cN ratR P) p = ratR.one) :
    ratO.le (ratR.mul (cN ratR 24) (ratR.mul (cN ratR K) (ratR.mul (cN ratR K) (cN ratR K))))
      (ratR.mul (ratR.mul (cN ratR (5 * (Y * Y))) (cN ratR (5 * (Y * Y)))) (BoxGood.tri M p)) := by
  have g := cn_le _ _ (natr K P Y M Y1 h)
  rw [SU2CharExp.cN_mul ratR (24 * (K * (K * K))), SU2CharExp.cN_mul ratR 24, SU2CharExp.cN_mul ratR K (K * K), SU2CharExp.cN_mul ratR K K,
    SU2CharExp.cN_mul ratR (5 * (Y * Y) * (5 * (Y * Y))), SU2CharExp.cN_mul ratR (5 * (Y * Y)) (5 * (Y * Y)), SU2CharExp.cN_mul ratR (M + 3), SU2CharExp.cN_mul ratR (M + 2) (M + 1)] at g
  refine byN (P * (P * P)) (Nat.mul_le_mul P1 (Nat.mul_le_mul P1 P1)) _ _ ?_
  have e : ratR.mul (cN ratR (P * (P * P))) (ratR.mul (ratR.mul (cN ratR (5 * (Y * Y))) (cN ratR (5 * (Y * Y)))) (BoxGood.tri M p)) =
      ratR.mul (ratR.mul (cN ratR (5 * (Y * Y))) (cN ratR (5 * (Y * Y)))) (ratR.mul (cN ratR (M + 3)) (ratR.mul (cN ratR (M + 2)) (cN ratR (M + 1)))) := by
    rw [SU2CharExp.cN_mul ratR P (P * P), SU2CharExp.cN_mul ratR P P]
    unfold BoxGood.tri
    generalize cN ratR (5 * (Y * Y)) = x1
    generalize cN ratR (M + 3) = x2
    generalize cN ratR (M + 2) = x3
    generalize cN ratR (M + 1) = x4
    have f : ratR.mul (ratR.mul (cN ratR P) (ratR.mul (cN ratR P) (cN ratR P))) (ratR.mul (ratR.mul x1 x1) (ratR.mul x2 (ratR.mul p (ratR.mul x3 (ratR.mul p (ratR.mul x4 p)))))) =
        ratR.mul (ratR.mul (ratR.mul (cN ratR P) p) (ratR.mul (ratR.mul (cN ratR P) p) (ratR.mul (cN ratR P) p))) (ratR.mul (ratR.mul x1 x1) (ratR.mul x2 (ratR.mul x3 x4))) := by
      generalize cN ratR P = x
      lib_ring
    rw [f, hp, ratR.one_mul, ratR.one_mul, ratR.one_mul]
  rw [e, ratR.mul_comm (cN ratR (P * (P * P)))]
  exact g

end BallNum

#print axioms BallNum.sq_ex
#print axioms BallNum.near
#print axioms BallNum.cost
#print axioms BallNum.ball
#print axioms BallNum.rat
