/-
  ym/SliceNum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8i): the numbers of ym/BoxSlice.
    kap2   (1 + x)^T ≤ 2 for 4 T x = 1
    sc     the cost of the holonomies is at most 20 times the bound of the action
    slice  **(tr W^T)² ≤ 128 d (5 Y²)^(2 m) (48 (M + 8)³)³ Σ_p Σ_q W^T(p, q)²** for the slice of a box with m + 1 sites, T = 2 k + 2 = 2^(J+1)
  The hypotheses are comparisons of natural numbers: w² ≥ 640 S T, 2^e ≥ 8 S T, Q² ≥ 320 T 2^e S, M + 7 = 4 Q² 2^e, M₁ (d + 1) ≤ P B with B ≤ b,
  (32 w² + 1) P ≤ Y (M₁ + 1), and 2^d at least the constants of the far fields; and the degree of the exact sums.
  M does not depend on the number of links except through S, so the power of the coupling comes from (48 (M + 8)³)³ only.
  The constant Y^(4 m) depends on the box.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxSlice
import ym.PsiNum

namespace SliceNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open MoveLocal (ct rp)
open SU2Char (cN)
open HolMove (kk kk_nn)
open HolLoss (Wp)
open GqPoly (dk)
open LinkVol (Z1)
open SmallVol (fM f0)
open GoodTr (St)
open CellMean (pk)
open BoxLoss (Cw)
open CellPick (cn_nn cn_le)
open BoxNum (byN c1 ge1 pow2 lt2)
open PsiNum (C2 pkn)
open SliceTree (sL tL Lb Pb links closed tree)

/-! ## small lemmas -/

theorem kk1 (x : Q) (x0 : ratO.le ratR.zero x) : ∀ n, ratO.le (ratR.mul (cN ratR (n + 1)) (ratR.add x x)) ratR.one → ratO.le (kk ratR (ratR.add ratR.one x) n) (ratR.add ratR.one (ratR.mul (cN ratR (n + 1)) (ratR.add x x)))
  | 0, _ => of_cert ratR ratO _ _ _ x0 (by
    show ratR.add (ratR.add ratR.one (ratR.mul (ratR.add ratR.one ratR.zero) (ratR.add x x))) (ratR.neg (ratR.add ratR.one x)) = x
    lib_ring)
  | n + 1, h => by
    have h' : ratO.le (ratR.mul (cN ratR (n + 1)) (ratR.add x x)) ratR.one := by
      refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ x0 x0) ?_) h
      show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR (n + 1))) (ratR.add x x)) (ratR.neg (ratR.mul (cN ratR (n + 1)) (ratR.add x x))) = _
      generalize cN ratR (n + 1) = y
      lib_ring
    have i := kk1 x x0 n h'
    have o : ratO.le ratR.zero (ratR.add ratR.one x) := nn_add ratR ratO _ _ one_nn x0
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ o (to_sub ratR ratO _ _ i)) (ratO.mul_nonneg _ _ x0 (to_sub ratR ratO _ _ h'))) ?_
    show ratR.add (ratR.add ratR.one (ratR.mul (ratR.add ratR.one (cN ratR (n + 1))) (ratR.add x x))) (ratR.neg (ratR.mul (ratR.add ratR.one x) (kk ratR (ratR.add ratR.one x) n))) = _
    generalize cN ratR (n + 1) = y
    generalize kk ratR (ratR.add ratR.one x) n = z
    lib_ring

/-- **the powers of κ stay below 2** -/
theorem kap2 (x : Q) (x0 : ratO.le ratR.zero x) (n : Nat) (h : ratR.mul (ratR.mul (cN ratR 4) (cN ratR (n + 1))) x = ratR.one) : ratO.le (kk ratR (ratR.add ratR.one x) n) (cN ratR 2) := by
  have y0 := ratO.mul_nonneg _ _ (cn_nn (n + 1)) x0
  have h1 : ratO.le (ratR.mul (cN ratR (n + 1)) (ratR.add x x)) ratR.one := by
    rw [← h]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ y0 y0) ?_
    show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (cN ratR (n + 1))) x) _ = _
    generalize cN ratR (n + 1) = y
    lib_ring
  refine ratO.le_trans _ _ _ (kk1 x x0 n h1) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h1) ?_)
  show ratR.add (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) _ = _
  generalize ratR.mul (cN ratR (n + 1)) (ratR.add x x) = y
  lib_ring

theorem ct_le {B : Type} (f : B → Bool) : ∀ l : List B, ct f l ≤ l.length
  | [] => Nat.le_refl 0
  | b :: l => by
    show cond (f b) (ct f l + 1) (ct f l) ≤ l.length + 1
    cases f b with
    | true => exact Nat.succ_le_succ (ct_le f l)
    | false => exact Nat.le_trans (ct_le f l) (Nat.le_succ _)
theorem ct_t {B : Type} (f : B → Bool) (h : ∀ b, f b = true) : ∀ l : List B, ct f l = l.length
  | [] => rfl
  | b :: l => by
    show cond (f b) (ct f l + 1) (ct f l) = l.length + 1
    rw [h b]
    exact congrArg (· + 1) (ct_t f h l)

/-- **the cost of the holonomies** -/
theorem sc (a b : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (x y : Nat) (hx : x ≤ L.length) (hy : y ≤ P.length) :
    ratO.le (BlockPick.Sc a b x y) (ratR.mul (cN ratR 20) (Mx a b L P)) := by
  have d1 := ratO.mul_nonneg _ _ a0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (cn_le _ _ hx)) (to_sub ratR ratO _ _ (cn_le _ _ hx)))
  have d2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ a0 (cn_nn 18)) (cn_nn L.length)
  have d3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ b0 (cn_nn 20)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (cn_le _ _ hy)) (to_sub ratR ratO _ _ (cn_le _ _ hy)))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ d1 d2) d3) ?_
  unfold BlockPick.Sc Mx BlockPick.tw
  have e : cN ratR 20 = ratR.add (ratR.add ratR.one ratR.one) (cN ratR 18) := by
    show ratR.add ratR.one (ratR.add ratR.one (cN ratR 18)) = _
    generalize cN ratR 18 = z
    lib_ring
  rw [e]
  generalize cN ratR 18 = z
  generalize cN ratR L.length = y1
  generalize cN ratR P.length = y2
  generalize cN ratR x = y3
  generalize cN ratR y = y4
  lib_ring

theorem twp : ∀ n, SemiConv.pw ratR BlockPick.tw n = cN ratR (2 ^ n)
  | 0 => c1.symm
  | n + 1 => by
    show ratR.mul BlockPick.tw (SemiConv.pw ratR BlockPick.tw n) = cN ratR (2 ^ n * 2)
    rw [twp n, SU2CharExp.cN_mul ratR (2 ^ n) 2, ratR.mul_comm]
    refine congrArg (ratR.mul (cN ratR (2 ^ n))) ?_
    show ratR.add ratR.one ratR.one = ratR.add ratR.one (ratR.add ratR.one ratR.zero)
    lib_ring
theorem hpw (h : Q) (h2 : ratR.add h h = ratR.one) : ∀ n, ratR.mul (cN ratR (2 ^ n)) (PolyCut.pw ratR h n) = ratR.one
  | 0 => by
    show ratR.mul (cN ratR 1) ratR.one = ratR.one
    rw [c1, ratR.one_mul]
  | n + 1 => by
    show ratR.mul (cN ratR (2 ^ n * 2)) (ratR.mul h (PolyCut.pw ratR h n)) = ratR.one
    have i := hpw h h2 n
    rw [SU2CharExp.cN_mul ratR (2 ^ n) 2]
    have e : ratR.mul (ratR.mul (cN ratR (2 ^ n)) (cN ratR 2)) (ratR.mul h (PolyCut.pw ratR h n)) = ratR.mul (ratR.add h h) (ratR.mul (cN ratR (2 ^ n)) (PolyCut.pw ratR h n)) := by
      show ratR.mul (ratR.mul (cN ratR (2 ^ n)) (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) _ = _
      generalize cN ratR (2 ^ n) = x
      generalize PolyCut.pw ratR h n = y
      lib_ring
    rw [e, h2, i, ratR.one_mul]
theorem ppw (R : Nat) : ∀ n, PolyCut.pw ratR (cN ratR R) n = cN ratR (R ^ n)
  | 0 => c1.symm
  | n + 1 => by
    show ratR.mul (cN ratR R) (PolyCut.pw ratR (cN ratR R) n) = cN ratR (R ^ n * R)
    rw [ppw R n, SU2CharExp.cN_mul ratR (R ^ n) R, ratR.mul_comm]

/-- the constant of the far values -/
def Cn (M : Nat) : Nat := (48 * ((M + 8) * ((M + 8) * (M + 8)))) ^ 3
/-- the constant of the lower bound of the trace -/
def Gn (m J M0 : Nat) : Nat := (4 * (C2 M0 ^ (m + 1) * (C2 M0 ^ (m + m + 3 + m) * C2 M0 ^ (m + m + 3 + m)))) ^ 2 ^ (J + 1)

/-- from the constants C₀ ≤ 8 V to the bound -/
theorem fin (C0 V C H X : Q) (hC : ratO.le C0 (ratR.mul (cN ratR 8) V)) (C00 : ratO.le ratR.zero C) (H0 : ratO.le ratR.zero H)
    (h : ratO.le X (ratR.mul (ratR.mul (ratR.add (ratR.mul C0 (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw)) (ratR.mul C0 (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw))) C) H)) :
    ratO.le X (ratR.mul (ratR.mul (ratR.mul (cN ratR 128) V) C) H) := by
  have t0 := BlockPick.nn1 _ BlockPick.tw1
  have t3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 t0) t0
  refine ratO.le_trans _ _ _ h (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ t3 t3) (to_sub ratR ratO _ _ hC)) C00) H0) ?_)
  have e : cN ratR 128 = ratR.mul (cN ratR 8) (ratR.add (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw) (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw)) := by
    rw [show (128 : Nat) = 8 * 16 from rfl, SU2CharExp.cN_mul ratR 8 16]
    exact congrArg (ratR.mul (cN ratR 8)) (by decide)
  rw [e]
  generalize cN ratR 8 = x
  generalize BlockPick.tw = y
  lib_ring

/-! ## the slice -/

section
variable (L : BoxKer.Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (a b : Q) (a0 : ratO.le ratR.zero a) (B : Nat) (hB : ratO.le (cN ratR B) b)
  (bi : Q) (bi0 : ratO.le ratR.zero bi) (hbi : ratR.mul b bi = ratR.one)
  (S : Nat) (S1 : 1 ≤ S) (hS : ratO.le (Mx a b (Lb L m) (Pb L m)) (cN ratR S)) (k J : Nat) (hk : k + k + 1 = FormPow.ix (J + 1))
-- the numbers
variable (w : Nat) (ow : 1 ≤ w) (hw : 640 * (S * (k + k + 2)) ≤ w * w) (e : Nat) (he : 8 * (S * (k + k + 2)) ≤ 2 ^ e)
  (Q' : Nat) (hQ1 : 0 < Q') (hQ : 320 * ((k + k + 2) * 2 ^ e * S) ≤ Q' * Q') (M : Nat) (hM : M + 7 = 4 * (Q' * Q') * 2 ^ e)
  (u M0 : Nat) (hu : u + 1 = 4 * (w * w)) (hM0 : M0 + 7 = (u + 1) * (12 * (u + 1)))
  (d : Nat) (hd1 : 8 * ((k + k + 2) * 2 ^ e) ≤ 2 ^ (d + 1)) (hd2 : 8 * (Cn M * Gn m J M0) ≤ 2 ^ d)
  (P' : Nat) (P1 : 1 ≤ P') (hP : (Pb L m).length ≤ P') (M1 : Nat) (hM1 : M1 * (d + 1) ≤ P' * B) (Y : Nat) (Y1 : 1 ≤ Y) (hY : (4 * (w * w) * 4 + 4 * (w * w) * 4 + 1) * P' ≤ Y * (M1 + 1))
-- the exact sums
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
  (hE : M + 11 + 12 * dgr a b (Lb L m) (Pb L m) (8 * S + (d + 1)) ≤ E) (hE' : (m + m + 3 + m) * (dgr a b (Lb L m) (Pb L m) (8 * S + (d + 1)) * 2) ≤ E)
  (hE1 : dk 4 M1 ≤ E) (hE2 : dk (dk 4 M1) (m + m) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (hMD : M0 + 7 + 4 ≤ D) (hkD : 4 * (w * w) * 4 + 4 * (w * w) * 4 ≤ D) (hM1D : M1 ≤ D)

include hV a0 hB bi0 hbi S1 hS hk ow hw he hQ1 hQ hM hu hM0 hd1 hd2 P1 hP hM1 Y1 hY w0 w11 hq hx hE hE' hE1 hE2 hD hMD hkD hM1D in
/-- **the loss of the slice of a box, with natural numbers** -/
theorem slice :
    ratO.le (ratR.mul (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => (Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) p p)) (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => (Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) p p)))
      (ratR.mul (cN ratR (128 * (d * (5 * (Y * Y)) ^ (m + m)) * Cn M))
        (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun q => ratR.mul ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) p q) ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) p q))))) := by
  have b0 : ratO.le ratR.zero b := ratO.le_trans _ _ _ (cn_nn B) hB
  have T1 : 1 ≤ k + k + 2 := Nat.succ_le_succ (Nat.zero_le _)
  have ST : 1 ≤ S * (k + k + 2) := Nat.mul_le_mul S1 T1
  have e8 : 8 ≤ 2 ^ e := Nat.le_trans (Nat.mul_le_mul_left 8 ST) he
  have X0 := BoxNum.mx0 a b (Lb L m) (Pb L m) a0 b0
  -- the inverses
  obtain ⟨θ, θ0, hθ⟩ := SideBg.inv_ex w ow
  obtain ⟨c, c0, hc⟩ := SideBg.inv_ex (32 * (k + k + 2)) (Nat.mul_le_mul (show 1 ≤ 32 by decide) T1)
  obtain ⟨p, p0, hp⟩ := SideBg.inv_ex P' P1
  obtain ⟨h, h0, hh⟩ := SideBg.inv_ex 2 (by decide)
  have h2 : ratR.add h h = ratR.one := by
    rw [← hh]
    show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) h
    lib_ring
  have C1 : 1 ≤ Cn M := ge1 _ (Nat.mul_le_mul (show 1 ≤ 48 by decide) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))))) 3
  obtain ⟨δ, δ0, hδ⟩ := SideBg.inv_ex (4 * Cn M) (Nat.mul_le_mul (show 1 ≤ 4 by decide) C1)
  -- the orders
  have hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b (Lb L m) (Pb L m))) (cN ratR (8 * S + 1)) := by
    refine ratO.le_trans _ _ _ ?_ (cn_le (8 * S) _ (Nat.le_add_right _ 1))
    rw [SU2CharExp.cN_mul ratR 8 S]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_nn 8) (to_sub ratR ratO _ _ hS)) ?_
    generalize cN ratR 8 = x1
    generalize cN ratR S = x2
    generalize Mx a b (Lb L m) (Pb L m) = x3
    lib_ring
  have hlam : ratO.le (ExpGain.ex (8 * S + (d + 1)) (ratR.add (Mx a b (Lb L m) (Pb L m)) (Mx a b (Lb L m) (Pb L m)))) (SemiConv.pw ratR BlockPick.tw (4 * S)) := by
    rw [twp]
    refine ratO.le_trans _ _ _ (TrunStep.ex_mo _ _ _ (nn_add ratR ratO _ _ X0 X0) ?_) (ratO.le_trans _ _ _ (BoxNum.exS _ (2 * S)) (cn_le _ _ (Nat.le_of_eq ?_)))
    · rw [SU2CharExp.cN_mul ratR 2 S]
      have q := to_sub ratR ratO _ _ hS
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ q q) ?_
      show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) (cN ratR S)) _ = _
      generalize cN ratR S = x
      lib_ring
    · show (2 ^ 2) ^ (2 * S) = 2 ^ (4 * S)
      rw [← BoxNum.pm]
      refine congrArg (fun q => 2 ^ q) ?_
      show 2 * (2 * S) = 2 * 2 * S
      generalize (2 : Nat) = z
      lib_nat
  have he' : 4 * S * (k + k + 1 + 1 + (k + k + 1 + 1)) ≤ 2 ^ e := by
    refine Nat.le_trans (Nat.le_of_eq ?_) he
    show 4 * S * (k + k + 2 + (k + k + 2)) = 4 * 2 * (S * (k + k + 2))
    generalize k + k + 2 = x
    generalize (4 : Nat) = z
    lib_nat
  have hQ2 : ratO.le (ratR.mul (cN ratR (16 * ((k + k + 1 + 1) * 2 ^ e))) (BlockPick.Sc a b (ct (BlockMove.rk m 3) (Lb L m)) (ct (rp (BlockMove.rk m 3)) (Pb L m)))) (cN ratR (Q' * Q')) := by
    have s := sc a b a0 b0 (Lb L m) (Pb L m) _ _ (ct_le (BlockMove.rk m 3) (Lb L m)) (ct_le (rp (BlockMove.rk m 3)) (Pb L m))
    have g : 16 * ((k + k + 2) * 2 ^ e) * (20 * S) ≤ Q' * Q' := Nat.le_trans (Nat.le_of_eq (by
      show _ = 16 * 20 * ((k + k + 2) * 2 ^ e * S)
      generalize k + k + 2 = x
      generalize 2 ^ e = y
      generalize (16 : Nat) = z
      generalize (20 : Nat) = z'
      lib_nat)) hQ
    have g' := cn_le _ _ g
    rw [SU2CharExp.cN_mul ratR (16 * ((k + k + 2) * 2 ^ e)), SU2CharExp.cN_mul ratR 20 S] at g'
    have s2 : ratO.le (BlockPick.Sc a b (ct (BlockMove.rk m 3) (Lb L m)) (ct (rp (BlockMove.rk m 3)) (Pb L m))) (ratR.mul (cN ratR 20) (cN ratR S)) :=
      ratO.le_trans _ _ _ s (ExpProdTail.mul_le_l ratR ratO (cN ratR 20) (cn_nn 20) hS)
    exact ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ (cn_nn _) s2) g'
  -- the far fields
  have pkC : pk (Cw M) 3 = cN ratR (Cn M) := pkn _ 3
  have hδ' : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (pk (Cw M) 3)) δ) ratR.one := by
    rw [pkC, ← SU2CharExp.cN_mul ratR 4 (Cn M), hδ]
    exact ratO.le_refl _
  have η0 : ratO.le ratR.zero (PolyCut.pw ratR h d) := BallMass.pw_nn h h0 d
  have eη := hpw h h2 d
  have hS' : ratO.le (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (PolyCut.pw ratR h d) (cN ratR (Gn m J M0)))) (ratR.mul ratR.one δ) := by
    refine byN (2 ^ d * (4 * Cn M)) (Nat.mul_le_mul (ge1 2 (by decide) d) (Nat.mul_le_mul (show 1 ≤ 4 by decide) C1)) _ _ ?_
    rw [SU2CharExp.cN_mul ratR (2 ^ d) (4 * Cn M)]
    have e1 : ratR.mul (ratR.mul (cN ratR (2 ^ d)) (cN ratR (4 * Cn M))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (PolyCut.pw ratR h d) (cN ratR (Gn m J M0)))) =
        ratR.mul (ratR.mul (cN ratR (2 ^ d)) (PolyCut.pw ratR h d)) (ratR.mul (ratR.mul (cN ratR 2) (cN ratR (4 * Cn M))) (cN ratR (Gn m J M0))) := by
      show _ = ratR.mul _ (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) _) _)
      generalize cN ratR (2 ^ d) = x1
      generalize cN ratR (4 * Cn M) = x2
      generalize cN ratR (Gn m J M0) = x3
      generalize PolyCut.pw ratR h d = x4
      lib_ring
    have e2 : ratR.mul (ratR.mul (cN ratR (2 ^ d)) (cN ratR (4 * Cn M))) (ratR.mul ratR.one δ) = ratR.mul (cN ratR (2 ^ d)) (ratR.mul (cN ratR (4 * Cn M)) δ) := by
      generalize cN ratR (2 ^ d) = x1
      generalize cN ratR (4 * Cn M) = x2
      lib_ring
    rw [e1, e2, eη, hδ, ratR.one_mul, ratR.mul_comm _ ratR.one, ratR.one_mul, ← SU2CharExp.cN_mul ratR 2 (4 * Cn M), ← SU2CharExp.cN_mul ratR (2 * (4 * Cn M))]
    refine cn_le _ _ (Nat.le_trans (Nat.le_of_eq ?_) hd2)
    show _ = 2 * 4 * _
    generalize Cn M = x
    generalize Gn m J M0 = y
    generalize (4 : Nat) = z
    lib_nat
  -- the small fields
  have hh2 : ratR.add (ratR.mul p h) (ratR.mul p h) = p := by
    have x : ratR.add (ratR.mul p h) (ratR.mul p h) = ratR.mul (ratR.add h h) p := by lib_ring
    rw [x, h2, ratR.one_mul]
  have pp1 : ratO.le p ratR.one := by
    refine byN P' P1 _ _ ?_
    rw [hp, ratR.mul_comm _ ratR.one, ratR.one_mul, ← c1]
    exact cn_le _ _ P1
  have ρ0 := ratO.mul_nonneg _ _ p0 h0
  have ρ2 : ratO.le (ratR.add (ratR.mul p h) (ratR.mul p h)) ratR.one := by
    rw [hh2]
    exact pp1
  have hρ : ratO.le (ratR.mul (ratR.mul p h) (ratR.add (cN ratR (Pb L m).length) (cN ratR (Pb L m).length))) ratR.one := by
    have x : ratR.mul (ratR.mul p h) (ratR.add (cN ratR (Pb L m).length) (cN ratR (Pb L m).length)) = ratR.mul (ratR.add (ratR.mul p h) (ratR.mul p h)) (cN ratR (Pb L m).length) := by
      generalize cN ratR (Pb L m).length = y
      lib_ring
    rw [x, hh2, ← hp, ratR.mul_comm (cN ratR P') p]
    exact ExpProdTail.mul_le_l ratR ratO p p0 (cn_le _ _ hP)
  have hbe : ratR.mul b (ratR.mul (cN ratR (d + 1)) bi) = cN ratR (d + 1) := by
    have x : ratR.mul b (ratR.mul (cN ratR (d + 1)) bi) = ratR.mul (ratR.mul b bi) (cN ratR (d + 1)) := by
      generalize cN ratR (d + 1) = y
      lib_ring
    rw [x, hbi, ratR.one_mul]
  have hβ : ratO.le (ratR.mul (cN ratR M1) (ratR.mul (ratR.mul p h) (ratR.mul (cN ratR (d + 1)) bi))) h := by
    have g := cn_le _ _ hM1
    rw [SU2CharExp.cN_mul ratR M1, SU2CharExp.cN_mul ratR P' B] at g
    have pb := ratO.mul_nonneg _ _ h0 (ratO.mul_nonneg _ _ p0 bi0)
    have c1' := ratO.mul_nonneg _ _ pb (to_sub ratR ratO _ _ g)
    have c2' := ratO.mul_nonneg _ _ pb (ratO.mul_nonneg _ _ (cn_nn P') (to_sub ratR ratO _ _ hB))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ c1' c2') ?_
    have x : h = ratR.mul h (ratR.mul (ratR.mul (cN ratR P') p) (ratR.mul b bi)) := by
      rw [hp, hbi, ratR.one_mul, ratR.mul_comm, ratR.one_mul]
    refine Eq.trans (congrArg (fun q => ratR.add q (ratR.neg (ratR.mul (cN ratR M1) (ratR.mul (ratR.mul p h) (ratR.mul (cN ratR (d + 1)) bi))))) x) ?_
    generalize cN ratR P' = y1
    generalize cN ratR (d + 1) = y2
    generalize cN ratR M1 = y3
    generalize cN ratR B = y4
    lib_ring
  -- the displacements
  have hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add (ratR.mul θ θ) (ratR.mul θ θ)) := by
    have i0 : ratO.le ratR.zero (ir (k + k + 1)) := CellPick.iv0 _
    have i1 : ratO.le (ir (k + k + 1)) ratR.one := by
      rw [← CellPick.iv_e (k + k + 1)]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_nn (k + k + 1)) i0) ?_
      show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR (k + k + 1))) (ir (k + k + 1))) (ratR.neg (ir (k + k + 1))) = _
      generalize cN ratR (k + k + 1) = x1
      generalize ir (k + k + 1) = x2
      lib_ring
    have ii := PlaqMove.mul_sq ratR ratO _ _ _ _ i0 one_nn i1 i1
    rw [ratR.one_mul] at ii
    have s0 := TwistGap.sq0 ratR ratO θ
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s0 (ratO.mul_nonneg _ _ s0 (to_sub ratR ratO _ _ ii))) ?_
    generalize ir (k + k + 1) = x2
    lib_ring
  have hcs : ratO.le (FlatStep.cs ratR a b (ratR.mul θ θ) θ (ct (fun _ => true) (Lb L m)) (ct (rp (fun _ => true)) (Pb L m))) c := by
    rw [ct_t _ (fun _ => rfl) (Lb L m), ct_t (rp (fun _ => true)) (fun _ => rfl) (Pb L m)]
    exact BallNum.cost w ow θ hθ a b (Lb L m) (Pb L m) a0 S (k + k + 2) T1 hS hw c hc
  have hc8 : ratR.mul (ratR.mul (cN ratR 4) (cN ratR (k + k + 1 + 1))) (ratR.mul (cN ratR 8) c) = ratR.one := by
    show ratR.mul (ratR.mul (cN ratR 4) (cN ratR (k + k + 2))) (ratR.mul (cN ratR 8) c) = ratR.one
    rw [← hc, show 32 * (k + k + 2) = 4 * 8 * (k + k + 2) from rfl, SU2CharExp.cN_mul ratR (4 * 8), SU2CharExp.cN_mul ratR 4 8]
    generalize cN ratR 4 = x1
    generalize cN ratR 8 = x2
    generalize cN ratR (k + k + 2) = x3
    lib_ring
  have c80 := ratO.mul_nonneg _ _ (cn_nn 8) c0
  have c8 : ratO.le (ratR.mul (cN ratR 8) c) ratR.one := by
    rw [← hc]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (cn_le 8 (32 * (k + k + 2)) (Nat.mul_le_mul (show 8 ≤ 32 by decide) T1))) c0) ?_
    generalize cN ratR 8 = x1
    generalize cN ratR (32 * (k + k + 2)) = x2
    lib_ring
  have hG : ratO.le ratR.one (ratR.mul (cN ratR (2 ^ (d + 1))) c) := by
    have g : 32 * (k + k + 2) ≤ 2 ^ (d + 1) := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ (show 32 ≤ 8 * 8 by decide)) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (k + k + 2) e8)) hd1))
      generalize k + k + 2 = x
      generalize (8 : Nat) = z
      lib_nat
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ hc.symm) ?_
    exact ratO.mul_le_mul_right _ _ _ (cn_le _ _ g) c0
  have hκ := BoxNum.kap (cN ratR (2 ^ (d + 1))) c (cN ratR 8) (ExpGain.ex (8 * S + (d + 1) + (8 * S + (d + 1))) c) (cn_nn _) c0 (ExpGain.ex_nn _ _ c0) (cn_le 3 8 (by decide)) c8 hG (StartSmall.ex_up c c0 _)
  have κ0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.mul (cN ratR 8) c)) := nn_add ratR ratO _ _ one_nn c80
  have κ1 : ratO.le ratR.one (ratR.add ratR.one (ratR.mul (cN ratR 8) c)) := BlockPick.le1 _ c80
  have k2 := kap2 _ c80 (k + k + 1) hc8
  -- the ball
  obtain ⟨q, q0, hq4, hk0⟩ := BallNum.ball w ow θ hθ
  have hYr := BallNum.rat _ P' Y M1 P1 Y1 hY (ratR.add (ratR.mul p h) (ratR.mul p h)) (by rw [hh2]; exact hp)
  have pos1 : YMChain.Pos ratR ratO (ratR.mul p h) := by
    refine ⟨ρ0, fun z => HaarGenS.one_ne ?_⟩
    have x : ratR.mul (cN ratR P') (ratR.add (ratR.mul p h) (ratR.mul p h)) = ratR.one := by rw [hh2]; exact hp
    rw [z] at x
    rw [← x]
    generalize cN ratR P' = y
    lib_ring
  have μ0 := BoxGood.mu_pos θ w1 l1 D hx w11 w0 q q0 hq4 _ hkD hk0
  have hR := BoxGood.ratio θ w1 l1 D hx w11 w0 q q0 hq4 _ hkD hk0 (ratR.mul p h) pos1 ρ2 M1 hM1D (cN ratR (5 * (Y * Y))) (cn_nn _) hYr
  have Z0 : ratO.le ratR.zero (Z1 ratR w1 l1 (fM (ratR.mul p h) M1)) := I_nn ratR ratO _ _ w0 _ (fun x => BallMass.pw_nn _ (by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ ρ2) (ratO.mul_nonneg _ _ ρ0 (TrunStep.wb x.1 x.2).1)) ?_
    unfold f0
    generalize x.1.w = t
    lib_ring) M1)
  -- the trace from below
  have h16 : 16 * S ≤ w * w := Nat.le_trans (Nat.mul_le_mul (show 16 ≤ 640 by decide) (Nat.le_mul_of_pos_right S T1)) hw
  have w16 : 16 ≤ w * w := Nat.le_trans (Nat.mul_le_mul (show 16 ≤ 640 by decide) ST) hw
  have tp := PsiNum.top (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S) d w1 l1 k (links L m hV) (closed L m hV) a0 b0 w0 w11 E D hq hx M hE hE' hD (tree L m hV) J hk w ow θ hθ u M0 hu hM0 hMD S hS h16 w16
  -- the constant
  have d1 : 1 ≤ d := by
    cases d with
    | zero => exact absurd (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul C1 (ge1 _ (Nat.mul_le_mul (show 1 ≤ 4 by decide) (Nat.mul_le_mul (ge1 _ (Nat.mul_le_mul (show 1 ≤ 96 by decide) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))))) _) (Nat.mul_le_mul (ge1 _ (Nat.mul_le_mul (show 1 ≤ 96 by decide) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))))) _) (ge1 _ (Nat.mul_le_mul (show 1 ≤ 96 by decide) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))))) _)))) _))) hd2) (show ¬ (8 * (1 * 1) ≤ 2 ^ 0) by decide)
    | succ d => exact Nat.succ_le_succ (Nat.zero_le d)
  have R1 : 1 ≤ (5 * (Y * Y)) ^ (m + m) := ge1 _ (Nat.mul_le_mul (show 1 ≤ 5 by decide) (Nat.mul_le_mul Y1 Y1)) _
  have V1' : 1 ≤ d * (5 * (Y * Y)) ^ (m + m) := Nat.mul_le_mul d1 R1
  have eV : ratR.mul (cN ratR d) (PolyCut.pw ratR (cN ratR (5 * (Y * Y))) (m + m)) = cN ratR (d * (5 * (Y * Y)) ^ (m + m)) := by
    rw [ppw, ← SU2CharExp.cN_mul ratR]
  have kk1' : ∀ n, ratO.le ratR.one (kk ratR (ratR.add ratR.one (ratR.mul (cN ratR 8) c)) n) := fun n => by
    induction n with
    | zero => exact κ1
    | succ n ih =>
      have x := PlaqMove.mul_sq ratR ratO _ _ _ _ one_nn (ratO.le_trans _ _ _ one_nn ih) κ1 ih
      rw [ratR.one_mul] at x
      exact x
  have hC : ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (cN ratR d) (PolyCut.pw ratR (cN ratR (5 * (Y * Y))) (m + m))) (kk ratR (ratR.add ratR.one (ratR.mul (cN ratR 8) c)) (k + k + 1)))) := by
    rw [eV]
    have v1 := cn_le _ _ V1'
    rw [c1] at v1
    have x := PlaqMove.mul_sq ratR ratO _ _ _ _ one_nn (ratO.le_trans _ _ _ one_nn (kk1' (k + k + 1))) v1 (kk1' (k + k + 1))
    rw [ratR.one_mul] at x
    refine ratO.le_trans _ _ _ x (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_nn 3) (ratO.le_trans _ _ _ one_nn x)) ?_)
    show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) _
    generalize ratR.mul (cN ratR (d * (5 * (Y * Y)) ^ (m + m))) (kk ratR (ratR.add ratR.one (ratR.mul (cN ratR 8) c)) (k + k + 1)) = y
    lib_ring
  have r := BoxSlice.slice L m hV a b a0 b0 (8 * S) d hN w1 l1 w0 w11 E D hq hx k (4 * S) e Q' M hE hE' hD hlam he' (Nat.le_trans (by decide) e8) hd1 hQ1 hQ2 hM
    (PolyCut.pw ratR h d) η0 eη δ δ0 hδ' (ratR.mul p h) ρ0 ρ2 hρ M1 d (ratR.mul (cN ratR (d + 1)) bi) h (PolyCut.pw ratR h d) hβ (ratO.le_refl _) (R2aAbs.leq ratR ratO _ _ hbe.symm) (ratO.le_refl _) hE1 hE2
    θ (ratR.mul θ θ) c (ratR.add ratR.one (ratR.mul (cN ratR 8) c)) θ0 (BallNum.near w θ hθ) (TwistGap.sq0 ratR ratO θ) c0 hτ hcs hκ κ0 μ0 (cN ratR (5 * (Y * Y))) hR
    ratR.one one_nn Z0 (cN ratR (Gn m J M0)) tp hS' hC
  rw [eV, pkC] at r
  have cc : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (cN ratR (d * (5 * (Y * Y)) ^ (m + m))) (kk ratR (ratR.add ratR.one (ratR.mul (cN ratR 8) c)) (k + k + 1))))
      (ratR.mul (cN ratR 8) (cN ratR (d * (5 * (Y * Y)) ^ (m + m)))) := by
    have x := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cn_nn 4) (cn_nn (d * (5 * (Y * Y)) ^ (m + m)))) (to_sub ratR ratO _ _ k2)
    refine of_cert ratR ratO _ _ _ x ?_
    rw [show cN ratR 8 = ratR.mul (cN ratR 4) (cN ratR 2) from SU2CharExp.cN_mul ratR 4 2, show cN ratR 4 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) by decide]
    generalize cN ratR (d * (5 * (Y * Y)) ^ (m + m)) = y1
    generalize cN ratR 2 = y2
    generalize kk ratR _ (k + k + 1) = y3
    lib_ring
  have f := fin _ _ _ _ _ cc (cn_nn _) (I_nn ratR ratO _ _ (wn_nn w1 w0 _) _ (fun x => I_nn ratR ratO _ _ (wn_nn w1 w0 _) _ (fun y => TwistGap.sq0 ratR ratO _))) r
  rw [SU2CharExp.cN_mul ratR (128 * (d * (5 * (Y * Y)) ^ (m + m))) (Cn M), SU2CharExp.cN_mul ratR 128]
  exact f
end

end SliceNum

#print axioms SliceNum.kap2
#print axioms SliceNum.sc
#print axioms SliceNum.slice
