/-
  ym/SideBg — T45, CL1-b3, step 4b, route 3, step 3-5b1g: doubling the box one side at a time, and the spread flux on every shape met.
    fe, sb     the boxes 2^k (1,1,1,1), 2^k (2,1,1,1), 2^k (2,2,1,1), 2^k (2,2,2,1), 2^(k+1) (1,1,1,1), ...
    sb_four    the box 4 k of this sequence is the symmetric box 2^k
    box_act    on a box whose twisted planes have the areas 2 h1 and 2 h2 there is a field of unit quaternions with
               h1 h2 · action ≤ 8 (h1² + h2²)
    side_act   **on all boxes of the sequence from the fourth on there is a field with action at most 20**
    side_one   the reduction of ym/GainLoss for this sequence
  So the least action stays bounded on the shapes between two symmetric boxes.
  Status: the gain GainW and the link LinkCell along this sequence are not proved here.  Lean 4 core only, no axioms.
-/
import ym.GainLoss
import ym.SymBg

namespace SideBg

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SphPos
open TwistGap RectStokes TwistBox RotCross TorLink TwoBg
open GBox (stG stG_in)
open LatKer (ss)
open SU2Char (cN)
open YMChain (Pos)
open SymBg (bg bg_un bg_def bd ba ss_le ss_con)

/-! ## the sequence -/

/-- the quarter of n, rounded down -/
def fe : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | n + 4 => fe n + 1

/-- the n-th box -/
def sb (n : Nat) : St := (2 ^ fe (n + 3), 2 ^ fe (n + 2), 2 ^ fe (n + 1), 2 ^ fe n)

theorem fe_four : ∀ k : Nat, fe (4 * k) = k ∧ fe (4 * k + 1) = k ∧ fe (4 * k + 2) = k ∧ fe (4 * k + 3) = k
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | k + 1 => by
    obtain ⟨a, b, c, d⟩ := fe_four k
    exact ⟨congrArg Nat.succ a, congrArg Nat.succ b, congrArg Nat.succ c, congrArg Nat.succ d⟩

/-- **every fourth box is symmetric** -/
theorem sb_four (k : Nat) : sb (4 * k) = GainBox.qb k := by
  obtain ⟨a, b, c, d⟩ := fe_four k
  unfold sb GainBox.qb
  rw [a, b, c, d]

theorem sb_big : ∀ k : Nat, 1 ≤ k → GSeq.Big (sb (k + 3))
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | j + 1, _ => ⟨TwistRat.two_le (fe (j + 3)), TwistRat.two_le (fe (j + 2)), TwistRat.two_le (fe (j + 1)), TwistRat.two_le (fe j)⟩

/-! ## the background -/

theorem inv_ex (h : Nat) (hh : 0 < h) : ∃ v, nn v ∧ ratR.mul (cN ratR h) v = ratR.one := by
  have p := ActLog.cN_pos h hh
  exact ⟨invQ (cN ratR h), (inv_pos _ p).1, mul_invQ _ p.2⟩

/-- **the spread flux on a box with even areas** -/
theorem box_act (s : St) (h1 h2 : Nat) (n0 : 0 < s.1) (n1 : 0 < s.2.1) (e1 : s.2.2.1 * s.2.1 = (h1 + 1) + (h1 + 1)) (e2 : s.2.2.2 * s.1 = (h2 + 1) + (h2 + 1)) :
    ∃ f1 f2 : Nat → Q × Q, (∀ j, nq (f1 j) = ratR.one) ∧ (∀ j, nq (f2 j) = ratR.one) ∧
      ratO.le (ratR.mul (ratR.mul (cN ratR (h1 + 1)) (cN ratR (h2 + 1))) (ba f1 f2 s))
        (ratR.mul (cN ratR 8) (ratR.add (ratR.mul (cN ratR (h1 + 1)) (cN ratR (h1 + 1))) (ratR.mul (cN ratR (h2 + 1)) (cN ratR (h2 + 1))))) := by
  obtain ⟨t1, p1, q1⟩ := inv_ex (h1 + 1) (Nat.succ_pos _)
  obtain ⟨t2, p2, q2⟩ := inv_ex (h2 + 1) (Nat.succ_pos _)
  obtain ⟨M1, P1, U1, D1⟩ := flux t1 p1 h1 (R2aAbs.leq ratR ratO _ _ q1.symm)
  obtain ⟨M2, P2, U2, D2⟩ := flux t2 p2 h2 (R2aAbs.leq ratR ratO _ _ q2.symm)
  rw [← e1] at P1
  rw [← e2] at P2
  refine ⟨_, _, U1, U2, ?_⟩
  have a : ratO.le (ba (fs (rr t1) M1) (fs (rr t2) M2) s) (ss (fun _ => ratR.add (tt t1) (tt t2)) (stG s)) := ss_le _ _ _ (fun z hz =>
    ratO.le_trans _ _ _ (ss_le _ (dp (tt t1) (tt t2)) _ (fun p hp => bg_def s t1 t2 M1 M2 n0 n1 P1 P2 D1 D2 z (stG_in _ _ hz) p hp)) (R2aAbs.leq ratR ratO _ _ (by
      generalize tt t1 = a
      generalize tt t2 = b
      show ratR.add ratR.zero (ratR.add ratR.zero (ratR.add b (ratR.add a (ratR.add ratR.zero (ratR.add ratR.zero ratR.zero))))) = ratR.add a b
      lib_ring)))
  have c : ss (fun _ => ratR.add (tt t1) (tt t2)) (stG s) = ratR.mul (ratR.mul (cN ratR (s.2.2.1 * s.2.1)) (cN ratR (s.2.2.2 * s.1))) (ratR.add (tt t1) (tt t2)) := by
    rw [GBox.ss_st]
    show ss (fun _ => ss (fun _ => ss (fun _ => ss (fun _ => _) (rg s.2.2.2)) (rg s.2.2.1)) (rg s.2.1)) (rg s.1) = _
    rw [ss_con, ss_con, ss_con, ss_con, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
    lib_ring
  rw [c, e1, e2, SU2Char.cN_add ratR (h1 + 1) (h1 + 1), SU2Char.cN_add ratR (h2 + 1) (h2 + 1)] at a
  have x0 := B2Box.cN_nn ratR ratO one_nn (h1 + 1)
  have y0 := B2Box.cN_nn ratR ratO one_nn (h2 + 1)
  generalize ba (fs (rr t1) M1) (fs (rr t2) M2) s = A at a ⊢
  generalize cN ratR (h1 + 1) = x at a q1 x0 ⊢
  generalize cN ratR (h2 + 1) = y at a q2 y0 ⊢
  have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ x0 y0) (UVRec.to_sub ratR ratO _ _ a)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.add (ratR.mul (cN ratR 8) (ratR.add (ratR.mul (ratR.mul y y) (ratR.mul (ratR.mul x t1) (ratR.mul x t1))) (ratR.mul (ratR.mul x x) (ratR.mul (ratR.mul y t2) (ratR.mul y t2)))))
    (ratR.neg (ratR.mul (ratR.mul x y) A))) ?_ ?_
  · rw [show cN ratR 8 = ratR.mul (cN ratR 2) (ratR.mul (cN ratR 2) (cN ratR 2)) from (SU2CharExp.cN_mul ratR 2 4).trans (congrArg _ (SU2CharExp.cN_mul ratR 2 2)),
      show cN ratR 2 = ratR.add ratR.one (ratR.add ratR.one ratR.zero) from rfl]
    unfold tt
    lib_ring
  · rw [q1, q2]
    generalize cN ratR 8 = e
    lib_ring

/-- the areas of the twisted planes differ by a factor at most 2 -/
def Rel (a b : Nat) : Prop := a = b ∨ a = b + b ∨ b = a + a

theorem areas : ∀ n : Nat, ∃ h1 h2, (sb (n + 4)).2.2.1 * (sb (n + 4)).2.1 = (h1 + 1) + (h1 + 1) ∧ (sb (n + 4)).2.2.2 * (sb (n + 4)).1 = (h2 + 1) + (h2 + 1) ∧ Rel (h1 + 1) (h2 + 1)
  | 0 => ⟨1, 1, rfl, rfl, Or.inl rfl⟩
  | 1 => ⟨1, 3, rfl, rfl, Or.inr (Or.inr rfl)⟩
  | 2 => ⟨3, 3, rfl, rfl, Or.inl rfl⟩
  | 3 => ⟨7, 3, rfl, rfl, Or.inr (Or.inl rfl)⟩
  | n + 4 => by
    obtain ⟨h1, h2, e1, e2, r⟩ := areas n
    refine ⟨4 * h1 + 3, 4 * h2 + 3, ?_, ?_, ?_⟩
    · show (sb (n + 4)).2.2.1 * 2 * ((sb (n + 4)).2.1 * 2) = _
      refine Eq.trans (b := ((sb (n + 4)).2.2.1 * (sb (n + 4)).2.1) * 4) (by
        generalize (sb (n + 4)).2.2.1 = a
        generalize (sb (n + 4)).2.1 = b
        lib_nat) ?_
      rw [e1]
      lib_nat
    · show (sb (n + 4)).2.2.2 * 2 * ((sb (n + 4)).1 * 2) = _
      refine Eq.trans (b := ((sb (n + 4)).2.2.2 * (sb (n + 4)).1) * 4) (by
        generalize (sb (n + 4)).2.2.2 = a
        generalize (sb (n + 4)).1 = b
        lib_nat) ?_
      rw [e2]
      lib_nat
    · have f : ∀ h : Nat, 4 * h + 3 + 1 = (h + 1) * 4 := fun h => by lib_nat
      rw [f, f]
      cases r with
      | inl r => exact Or.inl (by rw [r])
      | inr r =>
        cases r with
        | inl r =>
          refine Or.inr (Or.inl ?_)
          rw [r]
          generalize h2 + 1 = b
          lib_nat
        | inr r =>
          refine Or.inr (Or.inr ?_)
          rw [r]
          generalize h1 + 1 = b
          lib_nat

/-- 8 (x² + y²) ≤ 20 x y when the areas differ by a factor at most 2 -/
theorem rel_le (a b : Nat) (r : Rel a b) :
    ratO.le (ratR.mul (cN ratR 8) (ratR.add (ratR.mul (cN ratR a) (cN ratR a)) (ratR.mul (cN ratR b) (cN ratR b)))) (ratR.mul (ratR.mul (cN ratR a) (cN ratR b)) (cN ratR 20)) := by
  have four : cN ratR 4 = ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) := rfl
  have e20 : cN ratR 20 = ratR.mul (cN ratR 4) (ratR.add ratR.one (cN ratR 4)) := SU2CharExp.cN_mul ratR 4 5
  have e8 : cN ratR 8 = ratR.add (cN ratR 4) (cN ratR 4) := SU2Char.cN_add ratR 4 4
  have sq : ∀ c : Nat, ratO.le ratR.zero (ratR.mul (cN ratR c) (cN ratR c)) := fun c => ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn c) (B2Box.cN_nn ratR ratO one_nn c)
  rw [e20, e8, four]
  cases r with
  | inl r =>
    rw [r]
    have s := sq b
    have s2 := UVRec.nn_add ratR ratO _ _ s s
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ s2 s2) ?_
    generalize cN ratR b = y
    lib_ring
  | inr r =>
    cases r with
    | inl r =>
      rw [r, SU2Char.cN_add]
      refine R2aAbs.leq ratR ratO _ _ ?_
      generalize cN ratR b = y
      lib_ring
    | inr r =>
      rw [r, SU2Char.cN_add]
      refine R2aAbs.leq ratR ratO _ _ ?_
      generalize cN ratR a = y
      lib_ring

/-- **the spread flux on every box of the sequence has action at most 20** -/
theorem side_act (n : Nat) : ∃ f1 f2 : Nat → Q × Q, (∀ j, nq (f1 j) = ratR.one) ∧ (∀ j, nq (f2 j) = ratR.one) ∧ ratO.le (ba f1 f2 (sb (n + 4))) (cN ratR 20) := by
  obtain ⟨h1, h2, e1, e2, r⟩ := areas n
  obtain ⟨f1, f2, u1, u2, a⟩ := box_act (sb (n + 4)) h1 h2 (RpBox.p2 _) (RpBox.p2 _) e1 e2
  refine ⟨f1, f2, u1, u2, ?_⟩
  have b := UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ a (rel_le _ _ r))
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos (h1 + 1) (Nat.succ_pos _))
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos (h2 + 1) (Nat.succ_pos _))
  refine ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_)
  generalize ba f1 f2 (sb (n + 4)) = A
  generalize cN ratR (h1 + 1) = x
  generalize cN ratR (h2 + 1) = y
  generalize cN ratR 20 = c
  lib_ring

/-- **the weakened gain along this sequence is enough** -/
theorem side_one (κ r ρ : Q) (hκ : Pos ratR ratO κ) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (G : GainLoss.GainW (fun k => sb (k + 3)) κ r)
    (H : GainBox.LinkCell (fun k => sb (k + 3)) ρ) : ClosedOne.OneCell :=
  GainLoss.cell_of (fun k => sb (k + 3)) sb_big κ r ρ hκ hρ G H

end SideBg

#print axioms SideBg.sb_four
#print axioms SideBg.sb_big
#print axioms SideBg.box_act
#print axioms SideBg.areas
#print axioms SideBg.side_act
#print axioms SideBg.side_one
