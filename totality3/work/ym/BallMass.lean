/-
  ym/BallMass — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8f2): the weight of a ball of links from below with the
  right power.
    ck_lo    (k + 1)³ a_k² ≥ 1 for a_k = ∫ ((1 + re)/2)^k, so with ym/LinkMass a_k has the size k^(−3/2)
    a2       a_(2k) ≤ μ₁ + r^k a_k, μ₁ the weight of the links near 1 (SlicePath.s1b), where (4 + θ²) r ≥ 4
    ball_lo  **4 (2 k + 1)³ μ₁² ≥ 1 when 14 r^k ≤ 1**
  So k of the size 1/θ² is enough and μ₁ ≥ c θ³.  The bound of ym/TrFloor (mass) has the power (θ²)³ and logarithms; with it the power of
  the coupling in the loss would grow with the number of links.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkMass

namespace BallMass

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.AltFact
open UVRec (of_cert to_sub nn_add)
open GaussSum CellLoss CubeMono SliceGp LinkInv
open SU2Char (cN)
open WedgeLoss (hf hf2 hf_id)
open SlicePath (s1b)
open LinkMass (ck ck_s ck_0 ck_le)

theorem cn0 (n : Nat) : ratO.le ratR.zero (cN ratR n) := SU2CharExp.cN_nn ratR ratO one_nn n
theorem cn1 (n : Nat) : YMChain.Pos ratR ratO (cN ratR (n + 1)) := SU2CharExp.pos_of_ge_one ratR ratO one_nn HaarGenS.one_ne _ (Nat.succ_le_succ (Nat.zero_le n))
theorem cn_mo {a b : Nat} (h : a ≤ b) : ratO.le (cN ratR a) (cN ratR b) := by
  induction h with
  | refl => exact ratO.le_refl _
  | step _ ih =>
    refine ratO.le_trans _ _ _ ih (of_cert ratR ratO _ _ _ one_nn ?_)
    show ratR.add (ratR.add ratR.one (cN ratR _)) (ratR.neg (cN ratR _)) = ratR.one
    lib_ring
theorem pos_up (a b : Q) (ha : YMChain.Pos ratR ratO a) (hab : ratO.le a b) : YMChain.Pos ratR ratO b :=
  ⟨ratO.le_trans _ _ _ ha.1 hab, fun h => ha.2 (ratO.le_antisymm _ _ (h ▸ hab) ha.1)⟩
/-- 32 = 2³ 2² -/
theorem c32 : cN ratR 32 = ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) :=
  (SU2CharExp.cN_mul ratR 8 4).trans (by
    rw [show cN ratR 8 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) by decide,
      show cN ratR 4 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) by decide])
theorem psq (a : Q) (h : YMChain.Pos ratR ratO a) : YMChain.Pos ratR ratO (ratR.mul a a) := B2Box.pos_mul ratR ratO _ _ h h

/-- one step from below -/
theorem stl (J A B a2 t X Y : Q) (F0 : YMChain.Pos ratR ratO (ratR.mul B B)) (t0 : ratO.le ratR.zero t)
    (k1 : ratR.mul (ratR.mul a2 (ratR.mul a2 a2)) (ratR.mul A A) = ratR.add (ratR.mul (ratR.mul B B) J) t)
    (r : ratR.mul B Y = ratR.mul A X) (h : ratO.le ratR.one (ratR.mul J (ratR.mul X X))) :
    ratO.le ratR.one (ratR.mul (ratR.mul a2 (ratR.mul a2 a2)) (ratR.mul Y Y)) := by
  refine R2a7Skip.cancel ratR ratO _ _ _ F0 ?_
  have e : ratR.mul (ratR.mul B B) (ratR.mul (ratR.mul a2 (ratR.mul a2 a2)) (ratR.mul Y Y)) = ratR.mul (ratR.add (ratR.mul (ratR.mul B B) J) t) (ratR.mul X X) := by
    rw [← k1]
    refine Eq.trans (b := ratR.mul (ratR.mul a2 (ratR.mul a2 a2)) (ratR.mul (ratR.mul B Y) (ratR.mul B Y))) (by lib_ring) ?_
    rw [r]
    lib_ring
  rw [e]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ F0.1 (to_sub ratR ratO _ _ h)) (ratO.mul_nonneg _ _ t0 (SphPos.sq0 X))) ?_
  lib_ring

theorem pw_ad (x : Q) (n : Nat) : ∀ m, PolyCut.pw ratR x (m + n) = ratR.mul (PolyCut.pw ratR x m) (PolyCut.pw ratR x n)
  | 0 => by
    rw [Nat.zero_add]
    exact (ratR.one_mul _).symm
  | m + 1 => by
    rw [Nat.succ_add]
    show ratR.mul x (PolyCut.pw ratR x (m + n)) = ratR.mul (ratR.mul x (PolyCut.pw ratR x m)) (PolyCut.pw ratR x n)
    rw [pw_ad x n m]
    generalize PolyCut.pw ratR x m = a
    generalize PolyCut.pw ratR x n = b
    lib_ring

theorem pw_nn (x : Q) (h : ratO.le ratR.zero x) : ∀ m, ratO.le ratR.zero (PolyCut.pw ratR x m)
  | 0 => one_nn
  | m + 1 => ratO.mul_nonneg _ _ h (pw_nn x h m)
theorem pw_l1 (x : Q) (h : ratO.le ratR.zero x) (h1 : ratO.le x ratR.one) : ∀ m, ratO.le (PolyCut.pw ratR x m) ratR.one
  | 0 => ratO.le_refl _
  | m + 1 => ratO.le_trans _ _ _ (PlaqMove.mul_sq ratR ratO _ _ _ _ h one_nn h1 (pw_l1 x h h1 m)) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _))

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : ChiExp.Exa w l D) (w1 : sm ratR w l = ratR.one)

include hx w1 in
/-- **the moments from below** -/
theorem ck_lo : ∀ k, k ≤ D → ratO.le ratR.one (ratR.mul (ratR.mul (cN ratR (k + 1)) (ratR.mul (cN ratR (k + 1)) (cN ratR (k + 1)))) (ratR.mul (ck w l k) (ck w l k)))
  | 0, _ => by
    rw [ck_0 w l w1]
    exact R2aAbs.leq ratR ratO _ _ (by decide)
  | k + 1, h => by
    have ih := ck_lo k (Nat.le_trans (Nat.le_succ k) h)
    have r := ck_s w l D hx k h
    rw [← SU2Char.cN_add ratR (k + 3) (k + 3)] at r
    refine stl _ (cN ratR (2 * k + 3)) (cN ratR (k + 3 + (k + 3))) (cN ratR (k + 2)) (cN ratR (9 * (k * (k * k)) + (46 * (k * k) + (72 * k + 36)))) (ck w l k) (ck w l (k + 1))
      (psq _ (cn1 (k + 3 + (k + 2)))) (cn0 _) ?_ r ih
    rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2Char.cN_add]
    exact congrArg (cN ratR) (by lib_nat)

/-! ## the ball -/

variable (w0 : ∀ u, ratO.le ratR.zero (w u)) (θ r : Q) (r0 : ratO.le ratR.zero r) (hr : ratO.le (cN ratR 4) (ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) r))

/-- (1 + re)/2 -/
def hx1 (u : Un ratR) : Q := ratR.mul hf (ratR.add ratR.one u.1.w)
/-- the weight of the links near 1 -/
def mu1 : Q := I ratR w l (fun g => cond (s1b θ g.1) ratR.one ratR.zero)

theorem hx0 (u : Un ratR) : ratO.le ratR.zero (hx1 u) := ratO.mul_nonneg _ _ StepPair.hf_nn (TrunStep.wb u.1 u.2).1
theorem hx2 (u : Un ratR) : ratO.le (hx1 u) ratR.one := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ StepPair.hf_nn (TrunStep.wb u.1 u.2).2) ?_
  unfold hx1
  refine Eq.trans (b := ratR.add (ratR.add hf hf) (ratR.neg (ratR.mul hf (ratR.add ratR.one u.1.w)))) (by rw [hf2]) ?_
  generalize hf = z
  generalize u.1.w = x
  lib_ring

include hr in
/-- away from 1 -/
theorem far (u : Un ratR) (h : s1b θ u.1 = false) : ratO.le (hx1 u) r := by
  have a := WeightMass.far_s θ u h
  have c : YMChain.Pos ratR ratO (ratR.mul (cN ratR 4) (ratR.add (cN ratR 4) (ratR.mul θ θ))) := B2Box.pos_mul ratR ratO _ _ (cn1 3) (by
    refine pos_up (cN ratR 4) (ratR.add (cN ratR 4) (ratR.mul θ θ)) (cn1 3) (of_cert ratR ratO _ _ _ (SphPos.sq0 θ) ?_)
    lib_ring)
  refine R2a7Skip.cancel ratR ratO _ _ _ c ?_
  have e : ratR.mul (ratR.mul (cN ratR 4) (ratR.add (cN ratR 4) (ratR.mul θ θ))) (hx1 u) = ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) (ratR.add HaarChi.two (CellPick.tr u)) := by
    show ratR.mul (ratR.mul (cN ratR 4) (ratR.add (cN ratR 4) (ratR.mul θ θ))) (ratR.mul hf (ratR.add ratR.one u.1.w)) =
      ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) u.1.w))
    rw [show cN ratR 4 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) by decide]
    refine Eq.trans (b := ratR.mul (ratR.add hf hf) (ratR.mul (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul θ θ)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one u.1.w)))) ?_ ?_
    · generalize hf = z
      generalize u.1.w = x
      lib_ring
    · rw [hf_id]
      generalize u.1.w = x
      lib_ring
  rw [e]
  refine ratO.le_trans _ _ _ a ?_
  have b := ExpProdTail.mul_le_l ratR ratO (cN ratR 4) (cn0 4) hr
  rw [show ratR.mul (cN ratR 4) (cN ratR 4) = cN ratR 16 by decide] at b
  refine ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_)
  generalize cN ratR 4 = c
  lib_ring

include w0 r0 hr in
/-- **the moment of twice the order** -/
theorem a2 (k : Nat) : ratO.le (ck w l (k + k)) (ratR.add (mu1 w l θ) (ratR.mul (PolyCut.pw ratR r k) (ck w l k))) := by
  unfold mu1 ck
  rw [← I_c, ← I_ad]
  refine I_mo ratR ratO _ _ w0 _ _ (fun u => ?_)
  show ratO.le (PolyCut.pw ratR (hx1 u) (k + k)) (ratR.add (cond (s1b θ u.1) ratR.one ratR.zero) (ratR.mul (PolyCut.pw ratR r k) (PolyCut.pw ratR (hx1 u) k)))
  have x0 := hx0 u
  have p := ratO.mul_nonneg _ _ (pw_nn r r0 k) (pw_nn _ x0 k)
  cases e : s1b θ u.1 with
  | true =>
    refine ratO.le_trans _ _ _ (pw_l1 _ x0 (hx2 u) (k + k)) (of_cert ratR ratO _ _ _ p ?_)
    show ratR.add (ratR.add ratR.one (ratR.mul (PolyCut.pw ratR r k) (PolyCut.pw ratR (hx1 u) k))) (ratR.neg ratR.one) = _
    generalize ratR.mul (PolyCut.pw ratR r k) (PolyCut.pw ratR (hx1 u) k) = z
    lib_ring
  | false =>
    rw [pw_ad]
    refine ratO.le_trans _ _ _ (ratO.mul_le_mul_right _ _ _ (PolyCut.pw_mo ratR ratO one_nn _ _ x0 (far θ r hr u e) k) (pw_nn _ x0 k)) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.add ratR.zero (ratR.mul (PolyCut.pw ratR r k) (PolyCut.pw ratR (hx1 u) k))
    generalize ratR.mul (PolyCut.pw ratR r k) (PolyCut.pw ratR (hx1 u) k) = z
    lib_ring

/-- the numbers: n = 2 k + 1 ≤ 2 j -/
theorem num (n j s A B b : Q) (n0 : YMChain.Pos ratR ratO n) (j0 : ratO.le ratR.zero j) (hn : ratO.le n (ratR.add j j)) (s0 : ratO.le ratR.zero s)
    (hs : ratO.le (ratR.mul (cN ratR 14) s) ratR.one) (A0 : ratO.le ratR.zero A)
    (hA : ratO.le ratR.one (ratR.mul (ratR.mul n (ratR.mul n n)) (ratR.mul A A))) (hB : ratO.le (ratR.mul (ratR.mul j (ratR.mul j j)) (ratR.mul B B)) (cN ratR 6))
    (h : ratO.le A (ratR.add b (ratR.mul s B))) : ratO.le ratR.one (ratR.mul (cN ratR 4) (ratR.mul (ratR.mul n (ratR.mul n n)) (ratR.mul b b))) := by
  have two0 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := nn_add ratR ratO _ _ one_nn one_nn
  have n3 : YMChain.Pos ratR ratO (ratR.mul n (ratR.mul n n)) := B2Box.pos_mul ratR ratO _ _ n0 (psq _ n0)
  have jj := nn_add ratR ratO _ _ j0 j0
  have cube : ratO.le (ratR.mul n (ratR.mul n n)) (ratR.mul (ratR.add j j) (ratR.mul (ratR.add j j) (ratR.add j j))) :=
    PlaqMove.mul_sq ratR ratO _ _ _ _ n0.1 (ratO.mul_nonneg _ _ jj jj) hn (PlaqMove.mul_sq ratR ratO _ _ _ _ n0.1 jj hn hn)
  -- 2 s B ≤ A
  have q : ratO.le (ratR.add (ratR.mul s B) (ratR.mul s B)) A := by
    refine PolyLoss.rtQ _ _ A0 (R2a7Skip.cancel ratR ratO _ _ _ n3 (ratO.le_trans _ _ _ ?_ hA))
    have c1 := ratO.mul_le_mul_right _ _ _ cube (SphPos.sq0 (ratR.add (ratR.mul s B) (ratR.mul s B)))
    refine ratO.le_trans _ _ _ c1 ?_
    have t := ratO.mul_nonneg _ _ (cn0 14) s0
    have c2 : ratO.le (ratR.mul (ratR.mul (cN ratR 14) s) (ratR.mul (cN ratR 14) s)) ratR.one :=
      ratO.le_trans _ _ _ (PlaqMove.mul_sq ratR ratO _ _ _ _ t one_nn hs hs) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _))
    have c3 := ExpProdTail.mul_le_l ratR ratO (ratR.mul (cN ratR 32) (ratR.mul s s)) (ratO.mul_nonneg _ _ (cn0 32) (SphPos.sq0 s)) hB
    refine ratO.le_trans _ _ _ ?_ c2
    refine ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) c3) ?_
    · rw [c32]
      lib_ring
    · have e1 : ratR.mul (ratR.mul (cN ratR 14) s) (ratR.mul (cN ratR 14) s) = ratR.mul (cN ratR 196) (ratR.mul s s) := by
        rw [show cN ratR 196 = ratR.mul (cN ratR 14) (cN ratR 14) from SU2CharExp.cN_mul ratR 14 14]
        generalize cN ratR 14 = c
        lib_ring
      have e2 : ratR.mul (ratR.mul (cN ratR 32) (ratR.mul s s)) (cN ratR 6) = ratR.mul (cN ratR 192) (ratR.mul s s) := by
        rw [show cN ratR 192 = ratR.mul (cN ratR 32) (cN ratR 6) from SU2CharExp.cN_mul ratR 32 6]
        generalize cN ratR 32 = c
        generalize cN ratR 6 = d
        lib_ring
      rw [e1, e2]
      exact ratO.mul_le_mul_right _ _ _ (cn_mo (by decide)) (SphPos.sq0 s)
  have A2 : ratO.le A (ratR.add b b) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (to_sub ratR ratO _ _ h)) (to_sub ratR ratO _ _ q)) ?_
    lib_ring
  refine ratO.le_trans _ _ _ hA (ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ n3.1 (PlaqMove.mul_sq ratR ratO _ _ _ _ A0 (ratO.le_trans _ _ _ A0 A2) A2 A2)) (R2aAbs.leq ratR ratO _ _ ?_))
  rw [show cN ratR 4 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) by decide]
  lib_ring

include hx w1 w0 r0 hr in
/-- **the weight of the ball** -/
theorem ball_lo (k : Nat) (hD : k + k ≤ D) (hk : ratO.le (ratR.mul (cN ratR 14) (PolyCut.pw ratR r k)) ratR.one) :
    ratO.le ratR.one (ratR.mul (cN ratR 4) (ratR.mul (ratR.mul (cN ratR (k + k + 1)) (ratR.mul (cN ratR (k + k + 1)) (cN ratR (k + k + 1)))) (ratR.mul (mu1 w l θ) (mu1 w l θ)))) := by
  have kD : k ≤ D := Nat.le_trans (Nat.le_add_right k k) hD
  have cp : ∀ j, ratO.le ratR.zero (ck w l j) := fun j => I_nn ratR ratO _ _ w0 _ (fun u => pw_nn _ (hx0 u) j)
  refine num (cN ratR (k + k + 1)) (cN ratR (k + 1)) (PolyCut.pw ratR r k) (ck w l (k + k)) (ck w l k) (mu1 w l θ) (cn1 (k + k)) (cn0 _) ?_ (pw_nn r r0 k) hk (cp _)
    (ck_lo w l D hx w1 (k + k) hD) ?_ (a2 w l w0 θ r r0 hr k)
  · rw [← SU2Char.cN_add]
    exact cn_mo (by lib_nat_le)
  · refine ratO.le_trans _ _ _ ?_ (ck_le w l D hx w1 k kD)
    have c := cn0 (k + 1)
    have m1 : ratO.le (cN ratR (k + 1)) (cN ratR (k + 2)) := cn_mo (Nat.le_succ _)
    have m2 : ratO.le (cN ratR (k + 1)) (cN ratR (k + 3)) := cn_mo (Nat.le_add_right _ 2)
    have x := SphPos.sq0 (ck w l k)
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (PlaqMove.mul_sq ratR ratO (cN ratR (k + 1)) _ _ _ c (ratO.mul_nonneg _ _ (cn0 (k + 2)) (ratO.mul_nonneg _ _ c x)) m2
      (ratO.mul_le_mul_right _ _ _ m1 (ratO.mul_nonneg _ _ c x)))
    generalize cN ratR (k + 1) = a
    generalize ratR.mul (ck w l k) (ck w l k) = y
    lib_ring
end

end BallMass

#print axioms BallMass.ck_lo
#print axioms BallMass.a2
#print axioms BallMass.ball_lo
