/-
  ym/TruncGo — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8l): the bound of the loss of a box for all large orders
  of truncation.
    pow_up, pow_sc   the powers of a kernel are monotone, and V' ≤ ρ V gives V'^T ≤ ρ^T V^T, for sums with weights ≥ 0
    ve_go            **the kernel of the order 8 S + D + j is at most (1 + 2^(−D)) times the kernel of the order 8 S + D**
    go               **a bound V of the loss at the order 8 S + d + 1 gives the bound 4 V at every larger order**, if 2 T ≤ 2^(d+1)
    per_box          **for each box and each time there is C such that for every B ≥ 1 there is an order from which on the loss is at most
                     C B^28**, with one degree D₀ of the exact sums for all these orders
  The power 28 is the same for all boxes; C depends on the box, so this is not the statement Band0.
  The identification of the trace with the partition function of the box is not made here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PerBox

namespace TruncGo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open SU2Char (cN)
open HolMove (kk kk_nn)
open HolLoss (Wp)
open GqPoly (dk)
open CellPick (cn_nn cn_le)
open SliceTree (sL tL Lb Pb)
open PerBox (Bd)

/-! ## powers of kernels -/

section
variable {A : Type} (w : A → Q) (l : List A) (w0 : ∀ z, ratO.le ratR.zero (w z)) (V V' : A → A → Q) (V0 : ∀ x y, ratO.le ratR.zero (V x y))

include w0 V0 in
theorem pow_nn : ∀ n x y, ratO.le ratR.zero (pow ratR w V l n x y)
  | 0, x, y => V0 x y
  | n + 1, x, y => sm_nn ratR ratO _ l (fun z _ => ratO.mul_nonneg _ _ (w0 z) (ratO.mul_nonneg _ _ (V0 x z) (pow_nn n z y)))

variable (hV : ∀ x y, ratO.le (V x y) (V' x y))
include w0 V0 hV in
theorem pow_up : ∀ n x y, ratO.le (pow ratR w V l n x y) (pow ratR w V' l n x y)
  | 0, x, y => hV x y
  | n + 1, x, y => sm_mo ratR ratO _ _ l (fun z _ => by
    have p := pow_nn w l w0 V V0 n z y
    have i := pow_up n z y
    have q := PlaqMove.mul_sq ratR ratO _ _ _ _ (V0 x z) (ratO.le_trans _ _ _ p i) (hV x z) i
    exact ExpProdTail.mul_le_l ratR ratO (w z) (w0 z) q)

variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ∀ x y, ratO.le (V' x y) (ratR.mul ρ (V x y)))
include w0 V0 hV ρ0 hρ in
theorem pow_sc : ∀ n x y, ratO.le (pow ratR w V' l n x y) (ratR.mul (kk ratR ρ n) (pow ratR w V l n x y))
  | 0, x, y => hρ x y
  | n + 1, x, y => by
    show ratO.le (sm ratR (fun z => ratR.mul (w z) (ratR.mul (V' x z) (pow ratR w V' l n z y))) l) (ratR.mul (kk ratR ρ (n + 1)) (sm ratR (fun z => ratR.mul (w z) (ratR.mul (V x z) (pow ratR w V l n z y))) l))
    rw [← sm_sc ratR]
    refine sm_mo ratR ratO _ _ l (fun z _ => ?_)
    have p := pow_nn w l w0 V V0 n z y
    have k0 := kk_nn ratR ratO ρ ρ0 n
    have i := pow_sc n z y
    have q := PlaqMove.mul_sq ratR ratO _ _ _ _ (ratO.le_trans _ _ _ (V0 x z) (hV x z)) (ratO.mul_nonneg _ _ k0 p) (hρ x z) i
    refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO (w z) (w0 z) q) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.mul (ratR.mul ρ (kk ratR ρ n)) _
    generalize kk ratR ρ n = x1
    generalize pow ratR w V l n z y = x2
    generalize V x z = x3
    generalize w z = x4
    lib_ring
end

/-! ## the kernel of the slice -/

section
variable (n : Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (S : Nat) (hS : ratO.le (Mx a b L P) (cN ratR S))

theorem ve_e (N : Nat) (x y : Cf ratR n) : Ve n a b L P N x y = ExpGain.ex N (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) :=
  po_cof _ _ N

include a0 b0 in
theorem ve_up (N j : Nat) (x y : Cf ratR n) : ratO.le (Ve n a b L P N x y) (Ve n a b L P (N + j) x y) := by
  rw [ve_e, ve_e]
  exact TrunStep.ex_up _ (ax_bd n a b L P a0 b0 x y).1 N j

include a0 b0 hS in
/-- **the values of the kernel at two orders** -/
theorem ve_go (D j : Nat) (η : Q) (eη : ratR.mul (cN ratR (2 ^ D)) η = ratR.one) (x y : Cf ratR n) :
    ratO.le (Ve n a b L P (8 * S + D + j) x y) (ratR.mul (ratR.add ratR.one η) (Ve n a b L P (8 * S + D) x y)) := by
  rw [ve_e, ve_e]
  obtain ⟨h1, h2⟩ := ax_bd n a b L P a0 b0 x y
  generalize ratR.add (ax ratR a b L P n x y) (Mx a b L P) = z at h1 h2 ⊢
  have h4 : ratO.le (ratR.add z z) (cN ratR (8 * S + 1)) := by
    have s := to_sub ratR ratO _ _ hS
    have t := to_sub ratR ratO _ _ h2
    have r : ratO.le (ratR.add z z) (cN ratR (4 * S)) := by
      rw [SU2CharExp.cN_mul ratR 4 S]
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ t t) (ratO.mul_nonneg _ _ (cn_nn 4) s)) ?_
      show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (cN ratR S)) _ =
        ratR.add _ (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _)
      generalize cN ratR S = c
      generalize Mx a b L P = c'
      lib_ring
    exact ratO.le_trans _ _ _ r (cn_le _ _ (Nat.le_trans (Nat.mul_le_mul_right S (show 4 ≤ 8 by decide)) (Nat.le_succ _)))
  have f := ex_fine z h1 (8 * S) D j h4
  refine BoxNum.byN (2 ^ D) (BoxNum.ge1 2 (by decide) D) _ _ (ratO.le_trans _ _ _ f (R2aAbs.leq ratR ratO _ _ ?_))
  have e : ratR.mul (cN ratR (2 ^ D)) (ratR.mul (ratR.add ratR.one η) (ExpGain.ex (8 * S + D) z)) = ratR.mul (ratR.add (cN ratR (2 ^ D)) (ratR.mul (cN ratR (2 ^ D)) η)) (ExpGain.ex (8 * S + D) z) := by
    generalize cN ratR (2 ^ D) = c
    generalize ExpGain.ex (8 * S + D) z = c'
    lib_ring
  rw [e, eη]
  show ratR.mul (ratR.add ratR.one (cN ratR (2 ^ D))) _ = _
  generalize cN ratR (2 ^ D) = c
  lib_ring
end

/-! ## the slice of a box -/

section
variable (L : BoxKer.Tr) (m : Nat) (a b : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (S : Nat) (hS : ratO.le (Mx a b (Lb L m) (Pb L m)) (cN ratR S)) (k d : Nat)
  (hT : (k + k + 2) * 2 ≤ 2 ^ (d + 1))

include a0 b0 hS hT in
/-- **the bound of the loss at one order gives a bound at every larger order** -/
theorem go (j D0 V : Nat) (h : Bd L m a b k (8 * S + (d + 1)) D0 V) : Bd L m a b k (8 * S + (d + 1) + j) D0 (4 * V) := fun w1 l1 w0 w11 D hD hq hx => by
  have r := h w1 l1 w0 w11 D hD hq hx
  obtain ⟨η, η0, eη⟩ := SideBg.inv_ex (2 ^ (d + 1)) (BoxNum.ge1 2 (by decide) (d + 1))
  have o := wn_nn w1 w0 (m + m + 3 + m)
  have ov := wn_nn w1 w0 (m + 1)
  -- one step
  have W0 : ∀ x y, ratO.le ratR.zero (Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 x y) := fun x y =>
    I_nn ratR ratO _ _ ov _ (fun g => ve_nn (m + m + 3 + m) a b (Lb L m) (Pb L m) a0 b0 _ _ _)
  have W1 : ∀ x y, ratO.le (Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 x y) (Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 x y) := fun x y =>
    I_mo ratR ratO _ _ ov _ _ (fun g => ve_up (m + m + 3 + m) a b (Lb L m) (Pb L m) a0 b0 _ j _ _)
  have W2 : ∀ x y, ratO.le (Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 x y) (ratR.mul (ratR.add ratR.one η) (Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 x y)) := fun x y =>
    ratO.le_trans _ _ _ (I_mo ratR ratO _ _ ov _ _ (fun g => ve_go (m + m + 3 + m) a b (Lb L m) (Pb L m) a0 b0 S hS (d + 1) j η eη _ _)) (R2aAbs.leq ratR ratO _ _ (I_c ratR _ _ _ _))
  have ρ0 : ratO.le ratR.zero (ratR.add ratR.one η) := nn_add ratR ratO _ _ one_nn η0
  -- T steps
  have K0 : ∀ x y, ratO.le ratR.zero ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) x y) := pow_nn _ _ o _ W0 (k + k + 1)
  have K1 : ∀ x y, ratO.le ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) x y) ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 k) x y) := pow_up _ _ o _ _ W0 W1 (k + k + 1)
  have K2 : ∀ x y, ratO.le ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 k) x y) (ratR.mul (kk ratR (ratR.add ratR.one η) (k + k + 1)) ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) x y)) := pow_sc _ _ o _ _ W0 W1 _ ρ0 W2 (k + k + 1)
  have hη : ratO.le (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.add η η)) ratR.one := by
    rw [← eη]
    have q := ratO.mul_le_mul_right _ _ _ (cn_le _ _ hT) η0
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) q
    rw [SU2CharExp.cN_mul ratR (k + k + 2) 2]
    show ratR.mul (cN ratR (k + k + 2)) _ = ratR.mul (ratR.mul (cN ratR (k + k + 2)) (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) η
    generalize cN ratR (k + k + 2) = c
    lib_ring
  have k2 : ratO.le (kk ratR (ratR.add ratR.one η) (k + k + 1)) (cN ratR 2) := by
    refine ratO.le_trans _ _ _ (SliceNum.kk1 η η0 (k + k + 1) hη) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hη) ?_)
    show ratR.add (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) _ = _
    generalize ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.add η η) = c
    lib_ring
  have K3 : ∀ x y, ratO.le ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 k) x y) (ratR.mul (cN ratR 2) ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) x y)) := fun x y =>
    ratO.le_trans _ _ _ (K2 x y) (ratO.mul_le_mul_right _ _ _ k2 (K0 x y))
  -- the two sides
  have t0 : ratO.le ratR.zero (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => (Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 k) p p)) := I_nn ratR ratO _ _ o _ (fun p => ratO.le_trans _ _ _ (K0 p p) (K1 p p))
  have t1 : ratO.le (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => (Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 k) p p)) (ratR.mul (cN ratR 2) (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => (Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) p p))) :=
    ratO.le_trans _ _ _ (I_mo ratR ratO _ _ o _ _ (fun p => K3 p p)) (R2aAbs.leq ratR ratO _ _ (I_c ratR _ _ _ _))
  have h1 : ratO.le (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun q => ratR.mul ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) p q) ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) p q))))
      (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun q => ratR.mul ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 k) p q) ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 k) p q)))) :=
    I_mo ratR ratO _ _ o _ _ (fun p => I_mo ratR ratO _ _ o _ _ (fun q => PlaqMove.mul_sq ratR ratO _ _ _ _ (K0 p q) (ratO.le_trans _ _ _ (K0 p q) (K1 p q)) (K1 p q) (K1 p q)))
  have t2 := PlaqMove.mul_sq ratR ratO _ _ _ _ t0 (ratO.le_trans _ _ _ t0 t1) t1 t1
  refine ratO.le_trans _ _ _ t2 ?_
  rw [SU2CharExp.cN_mul ratR 4 V]
  have c4 := ratO.mul_nonneg _ _ (cn_nn 4) (to_sub ratR ratO _ _ r)
  have c5 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cn_nn 4) (cn_nn V)) (to_sub ratR ratO _ _ h1)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ c4 c5) ?_
  rw [show cN ratR 4 = ratR.mul (cN ratR 2) (cN ratR 2) from SU2CharExp.cN_mul ratR 2 2]
  generalize cN ratR 2 = c
  generalize cN ratR V = c'
  generalize I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => (Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) p p) = s1
  generalize I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun q => ratR.mul ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) p q) ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1)) w1 l1 k) p q))) = s2
  generalize I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun q => ratR.mul ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 k) p q) ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (8 * S + (d + 1) + j) w1 l1 k) p q))) = s3
  lib_ring
end

/-- **the loss of one box is at most a constant times a power of the coupling, for all large orders of truncation** -/
theorem per_box (L : BoxKer.Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (S0 : Nat) (S01 : 1 ≤ S0) (k J : Nat) (hk : k + k + 1 = FormPow.ix (J + 1)) :
    ∃ C, ∀ B, 1 ≤ B → ∀ a b : Q, ratO.le ratR.zero a → ratO.le (cN ratR B) b → ratO.le (Mx a b (Lb L m) (Pb L m)) (cN ratR (S0 * B)) →
      ∃ N D0, ∀ j, Bd L m a b k (N + j) D0 (C * B ^ 28) := by
  obtain ⟨C, hC⟩ := NumGrow.pick m (k + k + 2) S0 ((Pb L m).length + 1) J (Nat.succ_le_succ (Nat.zero_le _)) S01
  refine ⟨4 * C, fun B B1 a b a0 hB hS => ?_⟩
  obtain ⟨w, e, Q', M, u, M0, d, M1, Y, ow, hw, he, Q1, hQ, hM, hu, hM0, hd1, hd2, hM1, Y1, hY, hV'⟩ := hC B B1
  have bp : YMChain.Pos ratR ratO b := BallMass.pos_up _ _ (BoxNum.cpos B B1) hB
  have S1 : 1 ≤ S0 * B := Nat.mul_le_mul S01 B1
  generalize hx1 : M + 11 + 12 * dgr a b (Lb L m) (Pb L m) (8 * (S0 * B) + (d + 1)) = x1
  generalize hx2 : (m + m + 3 + m) * (dgr a b (Lb L m) (Pb L m) (8 * (S0 * B) + (d + 1)) * 2) = x2
  generalize hx3 : dk 4 M1 = x3
  generalize hx4 : dk x3 (m + m) = x4
  generalize hy1 : 4 * (w * w) * 4 + 4 * (w * w) * 4 = y1
  refine ⟨8 * (S0 * B) + (d + 1), (M + 2) + 3 * (x1 + x2 + (x3 + x4)) + 9 + (M0 + 7 + 4 + (y1 + M1)), fun j => ?_⟩
  have b0 : ratO.le ratR.zero b := ratO.le_trans _ _ _ (cn_nn B) hB
  have hT : (k + k + 2) * 2 ≤ 2 ^ (d + 1) := by
    refine Nat.le_trans ?_ hd1
    refine Nat.le_trans (Nat.mul_le_mul_left (k + k + 2) (show 2 ≤ 8 by decide)) ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_right _ (BoxNum.ge1 2 (by decide) e))
  have eV : 4 * C * B ^ 28 = 4 * (C * B ^ 28) := by
    generalize B ^ 28 = z
    generalize (4 : Nat) = z'
    lib_nat
  rw [eV]
  refine go L m a b a0 b0 (S0 * B) hS k d hT j _ (C * B ^ 28) (fun w1 l1 w0 w11 D hD hq hx => ?_)
  have r := SliceNum.slice L m hV a b a0 B hB (invQ b) (SphPos.inv_pos _ bp).1 (mul_invQ _ bp.2) (S0 * B) S1 hS k J hk w ow hw e he Q' Q1 hQ M hM u M0 hu hM0 d hd1 hd2
    ((Pb L m).length + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_succ _) M1 hM1 Y Y1 hY w1 l1 w0 w11 (x1 + x2 + (x3 + x4)) D hq hx
    (by
      rw [hx1]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (by
      rw [hx2]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    (by
      rw [hx3]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    (by
      rw [hx3, hx4]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))
    (Nat.le_trans (Nat.le_add_right _ _) hD)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) hD)
    (by
      rw [hy1]
      exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) hD)
    (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) hD)
  exact ratO.le_trans _ _ _ r (ratO.mul_le_mul_right _ _ _ (cn_le _ _ hV') (I_nn ratR ratO _ _ (wn_nn w1 w0 _) _ (fun x => I_nn ratR ratO _ _ (wn_nn w1 w0 _) _ (fun y => TwistGap.sq0 ratR ratO _))))

end TruncGo

#print axioms TruncGo.pow_sc
#print axioms TruncGo.ve_go
#print axioms TruncGo.go
#print axioms TruncGo.per_box
