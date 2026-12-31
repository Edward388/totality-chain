/-
  ym/CmpEx — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 13): the comparison Cmp of ym/ChartGrid
  holds.
    num      (1 + i)³ (1 + 3 i) ≤ (1 + ω)(1 − i) when 33 i ≤ ω ≤ 1
    cmp      **for every κ ≥ 1 + ω, ω > 0, there is i > 0 such that Cmp η κ l v σ' n k holds for every small set 0 < η ≤ i/8, every number of
             links n, every power k, every lower bound 0 < v ≤ 1 of the kernel, and σ' = 3 κ^n**
  The numbers are q = p + 1, δ = i = 1/p.  So ChartGrid.ch_un has no open hypothesis about the comparison with the grid; κ − 1 can be as small
  as one likes, at the price of a small set which gets smaller with it.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChartGrid

namespace CmpEx

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open SU2Char (cN)
open GridCount GridPt GridBe
open ChartGrid (Cmp)

/-- twice -/
def db (x : Q) : Q := ratR.add x x

theorem num (i ω : Q) (i0 : ratO.le ratR.zero i) (h : ratO.le (ratR.add (db (db (db (db (db i))))) i) ω) (w1 : ratO.le ω ratR.one) :
    ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one i) (ratR.mul (ratR.add ratR.one i) (ratR.add ratR.one i))) (ratR.add ratR.one (ratR.add i (ratR.add i i))))
      (ratR.mul (ratR.add ratR.one ω) (ratR.add ratR.one (ratR.neg i))) ∧ ratO.le i ratR.one := by
  have d : ∀ x, ratO.le ratR.zero x → ratO.le ratR.zero (db x) := fun x hx => nn_add ratR ratO _ _ hx hx
  have i1 : ratO.le i ratR.one := by
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (d _ (d _ (d _ (d _ (d _ i0))))) ?_) (ratO.le_trans _ _ _ h w1)
    generalize db (db (db (db (db i)))) = z
    lib_ring
  refine ⟨?_, i1⟩
  have k := to_sub ratR ratO _ _ i1
  have a := ratO.mul_nonneg _ _ i0 k
  have b := ratO.mul_nonneg _ _ i0 a
  have c := ratO.mul_nonneg _ _ i0 b
  have e := ratO.mul_nonneg _ _ i0 (to_sub ratR ratO _ _ w1)
  have a25 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (d _ (d _ (d _ (d _ a)))) (d _ (d _ (d _ a)))) a
  have b13 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (d _ (d _ (d _ b))) (d _ (d _ b))) b
  have c3 := nn_add ratR ratO _ _ (d _ c) c
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) e) (nn_add ratR ratO _ _ a25 (nn_add ratR ratO _ _ b13 c3))) ?_
  unfold db
  lib_ring

/-- the number p -/
theorem p_ex (ω : Q) (w0 : Pos ratR ratO ω) : ∃ (p : Nat) (i : Q), 1 ≤ p ∧ Pos ratR ratO i ∧ ratR.mul (cN ratR p) i = ratR.one ∧ ratO.le (ratR.add (db (db (db (db (db i))))) i) ω := by
  obtain ⟨p, hp, h⟩ := GridAll.ar (ratR.add (db (db (db (db (db ratR.one))))) ratR.one) ω w0
  have pp : Pos ratR ratO (cN ratR p) := BallMass.pos_up _ _ LimLe.one_pos (GridAll.c1 p hp)
  have i0 := SphPos.inv_pos _ pp
  have i1 : ratR.mul (cN ratR p) (invQ (cN ratR p)) = ratR.one := LibRat.mul_invQ _ pp.2
  refine ⟨p, invQ (cN ratR p), hp, i0, i1, ?_⟩
  have a := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) i0.1
  generalize invQ (cN ratR p) = i at i1 a ⊢
  generalize cN ratR p = P at i1 a
  have e : ratR.mul (ratR.add (ratR.mul P ω) (ratR.neg (ratR.add (db (db (db (db (db ratR.one))))) ratR.one))) i =
      ratR.add (ratR.mul (ratR.mul P i) ω) (ratR.neg (ratR.add (db (db (db (db (db i))))) i)) := by
    unfold db
    lib_ring
  rw [e, i1, ratR.one_mul] at a
  exact of_cert ratR ratO _ _ _ a rfl

/-- **the comparison with the grid** -/
theorem cmp (κ ω l : Q) (w0 : Pos ratR ratO ω) (w1 : ratO.le ω ratR.one) (hκ : ratO.le (ratR.add ratR.one ω) κ) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) :
    ∃ i, Pos ratR ratO i ∧ ∀ η, Pos ratR ratO η → ratO.le (D8 η) i → ∀ (v : Q) (n k : Nat), Pos ratR ratO v → ratO.le v ratR.one →
      Cmp η κ l v (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (MeasLoss.sp κ n)) n k := by
  obtain ⟨p, i, hp, i0, i1, h33⟩ := p_ex ω w0
  obtain ⟨hn, il⟩ := num i ω i0.1 h33 w1
  refine ⟨i, i0, fun η e0 he v n k v0 v1 => ?_⟩
  have d : ∀ x, ratO.le ratR.zero x → ratO.le ratR.zero (db x) := fun x hx => nn_add ratR ratO _ _ hx hx
  have qp : Pos ratR ratO (cN ratR (p + 1)) := BallMass.pos_up _ _ LimLe.one_pos (GridAll.c1 (p + 1) (Nat.succ_le_succ (Nat.zero_le p)))
  have j0 := SphPos.inv_pos _ qp
  have j1 : ratR.mul (cN ratR (p + 1)) (invQ (cN ratR (p + 1))) = ratR.one := LibRat.mul_invQ _ qp.2
  generalize invQ (cN ratR (p + 1)) = j at j0 j1
  have pn : ratO.le ratR.zero (cN ratR p) := BallMass.cn0 p
  have qe : cN ratR (p + 1) = ratR.mul (cN ratR p) (ratR.add ratR.one i) := by
    have e : ratR.mul (cN ratR p) (ratR.add ratR.one i) = ratR.add (ratR.mul (cN ratR p) i) (cN ratR p) := by
      generalize cN ratR p = P
      lib_ring
    rw [e, i1]
    rfl
  -- the small set
  have x0 : ratO.le ratR.zero (D8 η) := d _ (d _ (d _ e0.1))
  have xx := PlaqMove.mul_sq ratR ratO _ _ _ _ x0 i0.1 he he
  have ii : ratO.le (ratR.mul i i) i := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0.1 (to_sub ratR ratO _ _ il)) (by lib_ring)
  have x2 := ratO.le_trans _ _ _ xx ii
  have ri : ratO.le (rr η) i := by
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (SphPos.sq0 (D4 η)) ?_) x2
    unfold rr D8 D4
    lib_ring
  have i32 : ratO.le (ratR.add (ratR.add i i) i) ratR.one := by
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (d _ (d _ (d _ (d _ i0.1)))) (d _ (d _ (d _ i0.1)))) (nn_add ratR ratO _ _ (d _ (d _ i0.1)) (d _ i0.1))) ?_) (ratO.le_trans _ _ _ h33 w1)
    unfold db
    lib_ring
  have i1p : Pos ratR ratO (ratR.add ratR.one (ratR.neg i)) := BallMass.pos_up (ratR.add i i) _ (B2Box.pos_mul ratR ratO _ _ (BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO _ _ _ one_nn (by lib_ring)) : Pos ratR ratO (ratR.add ratR.one ratR.one)) i0 |> fun z => by
      have e : ratR.mul (ratR.add ratR.one ratR.one) i = ratR.add i i := by lib_ring
      rw [e] at z
      exact z) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ i32) (by lib_ring))
  have m1 : ratO.le (ratR.mul (ratR.mul (cN ratR p) j) (ratR.add ratR.one (rr η))) ratR.one := by
    have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ pn j0.1) (to_sub ratR ratO _ _ ri)
    have j1' := j1
    rw [qe] at j1'
    generalize rr η = r at a ⊢
    generalize cN ratR p = P at a j1' ⊢
    have e : ratR.mul (ratR.mul P (ratR.add ratR.one i)) j = ratR.add (ratR.mul (ratR.mul P j) (ratR.add ratR.one r)) (ratR.mul (ratR.mul P j) (ratR.add i (ratR.neg r))) := by lib_ring
    rw [e] at j1'
    have g : ratO.le (ratR.mul (ratR.mul P j) (ratR.add ratR.one r)) (ratR.add (ratR.mul (ratR.mul P j) (ratR.add ratR.one r)) (ratR.mul (ratR.mul P j) (ratR.add i (ratR.neg r)))) :=
      of_cert ratR ratO _ _ _ a (by lib_ring)
    rw [j1'] at g
    exact g
  have em : ratR.mul (ratR.mul (cN ratR p) j) (cN ratR (p + 1)) = cN ratR p := by
    have e : ratR.mul (ratR.mul (cN ratR p) j) (cN ratR (p + 1)) = ratR.mul (cN ratR p) (ratR.mul (cN ratR (p + 1)) j) := by
      generalize cN ratR (p + 1) = q
      generalize cN ratR p = P
      lib_ring
    rw [e, j1, ratR.mul_comm, ratR.one_mul]
  have h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one := by
    have s := to_sub ratR ratO _ _ x2
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s s) s) ?_) i32
    generalize D8 η = x
    lib_ring
  have hC : cu p (ratR.mul (ratR.mul (ratR.add ratR.one i) (ratR.mul (ratR.add ratR.one i) (ratR.add ratR.one i))) (ratR.add ratR.one (ratR.add i (ratR.add i i)))) =
      cu (p + 1) (ratR.add ratR.one (ratR.add i (ratR.add i i))) := by
    unfold cu
    rw [qe]
    generalize cN ratR p = P
    lib_ring
  have hk : ratO.le (ratR.mul (ratR.add ratR.one ω) (ratR.add ratR.one (ratR.neg i))) (ratR.mul κ (ratR.add ratR.one (ratR.neg i))) :=
    of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hκ) i1p.1) (by lib_ring)
  have κ1 : ratO.le ratR.one κ := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ w0.1 (by lib_ring)) hκ
  have lp : Pos ratR ratO l := ⟨l0, fun h => by
    rw [h] at hl
    exact LimLe.one_pos.2 (hl.symm.trans (by lib_ring))⟩
  have l1 : ratR.add ratR.one (ratR.neg l) = l := by
    rw [← hl]
    lib_ring
  have hσ : ratO.le (ratR.mul (MeasLoss.sp κ n) (ratR.add ratR.one l)) (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (MeasLoss.sp κ n)) (ratR.add ratR.one (ratR.neg l))) := by
    rw [l1]
    refine R2aAbs.leq ratR ratO _ _ ?_
    generalize MeasLoss.sp κ n = s
    have e : ratR.mul s (ratR.add ratR.one l) = ratR.mul s (ratR.add (ratR.add l l) l) := by rw [hl]
    rw [e]
    lib_ring
  exact MixExp.mx_ex η i (ratR.mul (cN ratR p) j) l _ κ p (p + 1) e0 i0 i1p (ratO.mul_nonneg _ _ pn j0.1) m1 em hp (Nat.le_succ p) hl l0 h3 hC (ratO.le_trans _ _ _ hn hk) κ1
    n k v l _ v0 v1 lp (by
      rw [l1]
      exact lp) hσ

end CmpEx
#print axioms CmpEx.num
#print axioms CmpEx.p_ex
#print axioms CmpEx.cmp
