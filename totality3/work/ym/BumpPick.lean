/-
  ym/BumpPick — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 15): the choice of the degree of the bump and of the
  size of the steps.
    pk       0 ≤ A < B:  C A^M ≤ δ B^M for some M
    cu_sc    N ≤ c k gives N³ ε ≤ c³ k³ ε
    pk_ge    the same with a degree at least a given number
    pk_tl    **one M with 3 N³ A^M ≤ δ k³ B^M for all N, k with N ≤ c k**: the condition hs of ym/BumpTail.rt_3
    pk_st    **then one d₀ > 0 with N³ M er(D, d) ≤ δ k³ B^M for all d ≤ d₀ and all N, k with N ≤ c k**: the errors of ym/GridCount
  So M depends on the ratio c of the ranges only, and the bound d₀ for the steps on c and M; neither depends on the number of grid points.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BumpTail
import ym.MKDecFlow
import ym.UpperRat
import ym.SphPos
import ym.SmallVol
import ym.BallMass

namespace BumpPick

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open GridBump GridCount
open LinkIntegral (pwR)

theorem pw_R (x : Q) : ∀ n, PolyCut.pw ratR x n = pwR ratR x n
  | 0 => rfl
  | n + 1 => by
    show ratR.mul x (PolyCut.pw ratR x n) = ratR.mul (pwR ratR x n) x
    rw [pw_R x n, ratR.mul_comm]

theorem pw_pos (x : Q) (h : YMChain.Pos ratR ratO x) : ∀ n, YMChain.Pos ratR ratO (PolyCut.pw ratR x n)
  | 0 => LimLe.one_pos
  | n + 1 => B2Box.pos_mul ratR ratO _ _ h (pw_pos x h n)

theorem c1_pos (C : Q) (C0 : ratO.le ratR.zero C) : YMChain.Pos ratR ratO (ratR.add C ratR.one) :=
  BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO _ _ _ C0 (by lib_ring))

/-- a number d₀ > 0 with C d ≤ η for d ≤ d₀ -/
theorem st (C η : Q) (C0 : ratO.le ratR.zero C) (e0 : YMChain.Pos ratR ratO η) :
    ∃ d0, YMChain.Pos ratR ratO d0 ∧ ∀ d, ratO.le ratR.zero d → ratO.le d d0 → ratO.le (ratR.mul C d) η := by
  have p := c1_pos C C0
  have i := LibRat.mul_invQ _ p.2
  refine ⟨ratR.mul η (invQ (ratR.add C ratR.one)), B2Box.pos_mul ratR ratO _ _ e0 (SphPos.inv_pos _ p), fun d a b => ?_⟩
  have i' : ratR.mul (ratR.add C ratR.one) (invQ (ratR.add C ratR.one)) = ratR.one := i
  have t := ratO.mul_nonneg _ _ p.1 (to_sub ratR ratO _ _ b)
  generalize invQ (ratR.add C ratR.one) = j at i' t
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ t a) ?_
  have e : ratR.add (ratR.mul (ratR.add C ratR.one) (ratR.add (ratR.mul η j) (ratR.neg d))) d =
      ratR.add (ratR.mul η (ratR.mul (ratR.add C ratR.one) j)) (ratR.neg (ratR.mul C d)) := by lib_ring
  rw [e, i']
  lib_ring

/-- **the choice of the degree** -/
theorem pk (A B C δ : Q) (A0 : ratO.le ratR.zero A) (B0 : YMChain.Pos ratR ratO B) (AB : YMChain.Pos ratR ratO (ratR.add B (ratR.neg A)))
    (C0 : ratO.le ratR.zero C) (d0 : YMChain.Pos ratR ratO δ) : ∃ M, ratO.le (ratR.mul C (PolyCut.pw ratR A M)) (ratR.mul δ (PolyCut.pw ratR B M)) := by
  have i : ratR.mul B (invQ B) = ratR.one := LibRat.mul_invQ _ B0.2
  have j0 := SphPos.inv_pos _ B0
  generalize invQ B = j at i j0
  have e1 : ratR.add ratR.one (ratR.neg (ratR.mul A j)) = ratR.mul (ratR.add B (ratR.neg A)) j := by
    rw [← i]
    lib_ring
  have e2 : A = ratR.mul (ratR.mul A j) B := by
    have a : ratR.mul (ratR.mul A j) B = ratR.mul A (ratR.mul B j) := by lib_ring
    rw [a, i]
    lib_ring
  obtain ⟨η, h0, h⟩ := st C δ C0 d0
  obtain ⟨M, hM⟩ := MKDecFlow.pw_small ratR ratO LimLe.one_pos.1 UpperRat.harchQ (ratR.mul A j) η (ratO.mul_nonneg _ _ A0 j0.1) (by
    rw [e1]
    exact B2Box.pos_mul ratR ratO _ _ AB j0) h0
  have p0 := (BumpIn.pw_m (ratR.mul A j) (ratR.mul A j) (ratO.mul_nonneg _ _ A0 j0.1) (ratO.le_refl _) M).2
  rw [← pw_R] at hM
  have k := h _ p0 hM
  refine ⟨M, ?_⟩
  have e3 : PolyCut.pw ratR A M = ratR.mul (PolyCut.pw ratR (ratR.mul A j) M) (PolyCut.pw ratR B M) := (congrArg (fun t => PolyCut.pw ratR t M) e2).trans (SmallVol.pw_mu _ _ M)
  rw [e3]
  exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ k) (pw_pos B B0 M).1) (by lib_ring)

/-- the same with a degree at least K0 -/
theorem pk_ge (K0 : Nat) (A B C δ : Q) (A0 : ratO.le ratR.zero A) (B0 : YMChain.Pos ratR ratO B) (AB : YMChain.Pos ratR ratO (ratR.add B (ratR.neg A)))
    (C0 : ratO.le ratR.zero C) (d0 : YMChain.Pos ratR ratO δ) : ∃ M, K0 ≤ M ∧ ratO.le (ratR.mul C (PolyCut.pw ratR A M)) (ratR.mul δ (PolyCut.pw ratR B M)) := by
  obtain ⟨M, h⟩ := pk A B C δ A0 B0 AB C0 d0
  refine ⟨M + K0, Nat.le_add_left K0 M, ?_⟩
  have a := BumpIn.pw_m A B A0 (of_cert ratR ratO _ _ _ AB.1 (by lib_ring)) K0
  have b := ratO.mul_nonneg _ _ a.2 (to_sub ratR ratO _ _ h)
  have c := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ d0.1 (pw_pos B B0 M).1) (to_sub ratR ratO _ _ a.1)
  rw [BallMass.pw_ad, BallMass.pw_ad]
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b c) (by lib_ring)

/-- c³ -/
def c3 (c : Nat) : Q := ratR.mul (cN ratR c) (ratR.mul (cN ratR c) (cN ratR c))
theorem c3_nn (c : Nat) : ratO.le ratR.zero (c3 c) := ratO.mul_nonneg _ _ (cn_nn c) (ratO.mul_nonneg _ _ (cn_nn c) (cn_nn c))

theorem cu_sc (c k N : Nat) (h : N ≤ c * k) (ε : Q) (e0 : ratO.le ratR.zero ε) : ratO.le (cu N ε) (ratR.mul (c3 c) (cu k ε)) := by
  have a := cn_le h
  rw [SU2CharExp.cN_mul] at a
  have n0 := cn_nn N
  have b0 := ratO.mul_nonneg _ _ (cn_nn c) (cn_nn k)
  have m := fun x y (g : ratO.le x y) (y0 : ratO.le ratR.zero y) => PlaqMove.mul_sq ratR ratO _ _ _ _ n0 y0 a g
  have s1 := m _ _ (ratO.le_refl ε) e0
  have s2 := m _ _ s1 (ratO.mul_nonneg _ _ b0 e0)
  have s3 := m _ _ s2 (ratO.mul_nonneg _ _ b0 (ratO.mul_nonneg _ _ b0 e0))
  refine ratO.le_trans _ _ _ s3 (R2aAbs.leq ratR ratO _ _ ?_)
  unfold c3 cu
  lib_ring

theorem cu_c (k : Nat) (a ε : Q) : cu k (ratR.mul a ε) = ratR.mul a (cu k ε) := by
  unfold cu
  lib_ring

/-- k³ x ≤ k³ y -/
theorem cu_mo (k : Nat) (x y : Q) (h : ratO.le x y) : ratO.le (cu k x) (cu k y) :=
  MeasLoss.ml _ _ _ (cn_nn k) (MeasLoss.ml _ _ _ (cn_nn k) (MeasLoss.ml _ _ _ (cn_nn k) h))

/-- **the degree for the tail** -/
theorem pk_tl (K0 : Nat) (A B δ : Q) (c : Nat) (A0 : ratO.le ratR.zero A) (B0 : YMChain.Pos ratR ratO B) (AB : YMChain.Pos ratR ratO (ratR.add B (ratR.neg A)))
    (d0 : YMChain.Pos ratR ratO δ) : ∃ M, K0 ≤ M ∧ ∀ N k, N ≤ c * k →
      ratO.le (ratR.add (cu N (PolyCut.pw ratR A M)) (ratR.add (cu N (PolyCut.pw ratR A M)) (cu N (PolyCut.pw ratR A M)))) (ratR.mul δ (cu k (PolyCut.pw ratR B M))) := by
  obtain ⟨M, hK, hM⟩ := pk_ge K0 A B (ratR.add (c3 c) (ratR.add (c3 c) (c3 c))) δ A0 B0 AB (nn_add ratR ratO _ _ (c3_nn c) (nn_add ratR ratO _ _ (c3_nn c) (c3_nn c))) d0
  refine ⟨M, hK, fun N k h => ?_⟩
  have p0 := (BumpIn.pw_m A A A0 (ratO.le_refl _) M).2
  have s := cu_sc c k N h _ p0
  have t := cu_mo k _ _ hM
  rw [cu_c, cu_c] at t
  have s' := to_sub ratR ratO _ _ s
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s' (nn_add ratR ratO _ _ s' s')) (to_sub ratR ratO _ _ t)) (by lib_ring)

/-- **the size of the steps** -/
theorem pk_st (B D δ : Q) (c M : Nat) (B0 : YMChain.Pos ratR ratO B) (D0 : ratO.le ratR.zero D) (d0 : YMChain.Pos ratR ratO δ) :
    ∃ s, YMChain.Pos ratR ratO s ∧ ∀ d, ratO.le ratR.zero d → ratO.le d s → ∀ N k, N ≤ c * k →
      ratO.le (cu N (ratR.mul (cN ratR M) (er D d))) (ratR.mul δ (cu k (PolyCut.pw ratR B M))) := by
  have e0 := ratO.mul_nonneg _ _ (cn_nn M) (er_nn D ratR.one D0 LimLe.one_pos.1)
  obtain ⟨s, s0, h⟩ := st (ratR.mul (c3 c) (ratR.mul (cN ratR M) (er D ratR.one))) (ratR.mul δ (PolyCut.pw ratR B M)) (ratO.mul_nonneg _ _ (c3_nn c) e0)
    (B2Box.pos_mul ratR ratO _ _ d0 (pw_pos B B0 M))
  refine ⟨s, s0, fun d a b N k hN => ?_⟩
  have u := cu_sc c k N hN _ (ratO.mul_nonneg _ _ (cn_nn M) (er_nn D d D0 a))
  refine ratO.le_trans _ _ _ u ?_
  have t := cu_mo k _ _ (h d a b)
  rw [cu_c k δ] at t
  rw [← cu_c]
  have e : ratR.mul (c3 c) (ratR.mul (cN ratR M) (er D d)) = ratR.mul (ratR.mul (c3 c) (ratR.mul (cN ratR M) (er D ratR.one))) d := by
    unfold er
    generalize c3 c = z
    lib_ring
  rw [e]
  exact t

end BumpPick
#print axioms BumpPick.pw_R
#print axioms BumpPick.pw_pos
#print axioms BumpPick.c1_pos
#print axioms BumpPick.st
#print axioms BumpPick.pk
#print axioms BumpPick.c3_nn
#print axioms BumpPick.cu_sc
#print axioms BumpPick.cu_c
#print axioms BumpPick.cu_mo
#print axioms BumpPick.pk_tl
#print axioms BumpPick.pk_st
#print axioms BumpPick.pk_ge
