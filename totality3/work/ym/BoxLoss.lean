/-
  ym/BoxLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 45a): the loss of a lattice slice against the square of
  its trace.  ym/SliceEnd bounds (1 - D)² Z from above by the sum of squares, ym/WeightLow bounds Z from below by the square of the trace.
    rat       504 · 4^(M+7) ≤ 48 (M+8)³ ∫ be: the largest value of the weight against its mean
    main      **(1 - D)² (tr W^T)² ≤ (48 (M+8)³)^n Σ_p Σ_q W^T(p,q)²**
  n is the number of links of the slice, so this is a bound for each box.  The conditions are inequalities between numbers.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SliceEnd
import ym.WeightLow

namespace BoxLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum RectStokes GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PushPoly PolyLoss
open InvLoss (di)
open CellMean (nu pk pk_le)
open GaugeProj (W)
open GaugeAct GaugeMid TrunStep SlicePath SliceLoss SliceEnd
open SU2Char (cN)
open WeightLow (mu1)

/-! ## powers -/

theorem mm (x y z u : Q) (x0 : ratO.le ratR.zero x) (z0 : ratO.le ratR.zero z) (h : ratO.le x y) (h' : ratO.le z u) : ratO.le (ratR.mul x z) (ratR.mul y u) :=
  of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ x0 h) (to_sub ratR ratO _ _ h')) (ratO.mul_nonneg _ _ z0 (to_sub ratR ratO _ _ h))) (by lib_ring)

theorem pk0 (x : Q) (h : ratO.le ratR.zero x) : ∀ n, ratO.le ratR.zero (pk x n)
  | 0 => one_nn
  | n + 1 => ratO.mul_nonneg _ _ h (pk0 x h n)
theorem pk_mo (x y : Q) (h0 : ratO.le ratR.zero x) (h : ratO.le x y) : ∀ n, ratO.le (pk x n) (pk y n)
  | 0 => ratO.le_refl _
  | n + 1 => mm x y _ _ h0 (pk0 x h0 n) h (pk_mo x y h0 h n)
theorem pk_mul (x y : Q) : ∀ n, pk (ratR.mul x y) n = ratR.mul (pk x n) (pk y n)
  | 0 => (ratR.one_mul _).symm
  | n + 1 => by
    show ratR.mul (ratR.mul x y) (pk (ratR.mul x y) n) = ratR.mul (ratR.mul x (pk x n)) (ratR.mul y (pk y n))
    rw [pk_mul x y n]
    generalize pk x n = u
    generalize pk y n = z
    lib_ring
theorem pk_p (x : Q) (h : YMChain.Pos ratR ratO x) : ∀ n, YMChain.Pos ratR ratO (pk x n)
  | 0 => HomPos.pos_ge _ (ratO.le_refl _)
  | n + 1 => HomPos.pos_mul _ _ h (pk_p x h n)

/-! ## the weight -/

/-- 48 (M+8)³ -/
def Cw (M : Nat) : Q := cN ratR (48 * ((M + 8) * ((M + 8) * (M + 8))))

theorem mu_low (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : ChiExp.Exa w l D) (M : Nat) (h : M + 7 + 4 ≤ D) :
    ratO.le (cN ratR (168 * 4 ^ (M + 5))) (ratR.mul (cN ratR ((M + 8) * ((M + 8) * (M + 8)))) (mu1 w l M)) := by
  unfold mu1
  rw [WeightMass.mass w l D hx (M + 7) h]
  exact WeightMass.low M

theorem four_pos : ∀ k, 1 ≤ 4 ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.le_trans (four_pos k) (Nat.le_mul_of_pos_right (4 ^ k) (by decide))

theorem mu_pos (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w0 : ∀ u, ratO.le ratR.zero (w u)) (hx : ChiExp.Exa w l D) (M : Nat) (h : M + 7 + 4 ≤ D) : YMChain.Pos ratR ratO (mu1 w l M) := by
  refine ⟨WeightLow.mu_nn w l w0 M, fun e => ?_⟩
  have a := mu_low w l D hx M h
  rw [e] at a
  have p : YMChain.Pos ratR ratO (cN ratR (168 * 4 ^ (M + 5))) := SU2CharExp.pos_of_ge_one ratR ratO one_nn HaarGenS.one_ne _
    (Nat.le_trans (four_pos (M + 5)) (Nat.le_mul_of_pos_left _ (by decide)))
  refine p.2 (ratO.le_antisymm _ _ (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)) p.1)
  generalize cN ratR ((M + 8) * ((M + 8) * (M + 8))) = z
  lib_ring

/-- **the largest value of the weight against its mean** -/
theorem rat (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : ChiExp.Exa w l D) (M : Nat) (h : M + 7 + 4 ≤ D) :
    ratO.le (CellPick.pkM (M + 7)) (ratR.mul (Cw M) (mu1 w l M)) := by
  have a := mu_low w l D hx M h
  have e : CellPick.pkM (M + 7) = ratR.mul (cN ratR 48) (cN ratR (168 * 4 ^ (M + 5))) := by
    unfold CellPick.pkM
    rw [WeightMass.p4_e, show ChiConv.nn 2 = cN ratR 3 from rfl, ← SU2CharExp.cN_mul ratR 3 3, ← SU2CharExp.cN_mul ratR (3 * 3), ← SU2CharExp.cN_mul ratR 48]
    refine congrArg (cN ratR) ?_
    show 3 * 3 * (56 * (4 ^ (M + 5) * 4 * 4)) = 48 * (168 * 4 ^ (M + 5))
    generalize 4 ^ (M + 5) = z
    lib_nat
  rw [e]
  unfold Cw
  rw [SU2CharExp.cN_mul ratR 48]
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (CellPick.cn_nn 48) (to_sub ratR ratO _ _ a)) ?_
  generalize cN ratR 48 = x
  generalize cN ratR ((M + 8) * ((M + 8) * (M + 8))) = y
  generalize cN ratR (168 * 4 ^ (M + 5)) = z
  lib_ring

/-! ## the slice -/

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E Dd : Nat) (hq : ∀ f, Pd Dd f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 Dd)
variable (M k : Nat) (hE : (M + 11) + (M + 11) + 0 + 12 * dgr a b L P (N + d) ≤ E) (hE' : n * (dgr a b L P (N + d) * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ Dd)
-- the numbers
variable (θ τ c κ K0 q η D : Q) (θ0 : ratO.le ratR.zero θ) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ L.length P.length) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ1 : ratO.le ratR.one κ)
  (hK : ratO.le (ExpGain.ex (N + d) (ratR.add (Mx a b L P) (Mx a b L P))) K0)
  (q0 : ratO.le ratR.zero q) (hq4 : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) q = cN ratR 16) (η0 : ratO.le ratR.zero η)
  (hη : ratO.le (ratR.mul (ratR.mul (cN ratR 56) (HaarChi.pw q (M + 7))) (cN ratR ((M + 8) * ((M + 8) * (M + 8))))) (ratR.mul (cN ratR (168 * 4 ^ (M + 5))) η))
  (hT : ratO.le (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.add (ratR.add κ (ratR.neg ratR.one)) (ratR.mul (ratR.add (ratR.mul K0 K0) (ratR.neg ratR.one)) (ratR.mul (ratR.mul (ratR.mul K0 K0) (ratR.mul K0 K0)) (ratR.mul (cN ratR n) η))))) D)
  (D1 : ratO.le D ratR.one)


/-- the trace of W^T -/
def Tr : Q := I ratR (wn w1 n) (ln l1 n) (di ratR (wn w1 n) (ln l1 n) (Wt n v s t a b L P (N + d) w1 l1) (k + k + 1))
/-- the sum of the squares -/
def Hs : Q := I ratR (wn w1 n) (ln l1 n) (fun p => I ratR (wn w1 n) (ln l1 n) (fun q =>
  ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) p q) (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) p q)))

include hL hP a0 b0 hN w0 w11 hq hx hE hE' hD θ0 τ0 c0 hτ hc hκ κ1 hK q0 hq4 η0 hη hT D1 in
/-- **the loss of a slice, with numbers as the only hypotheses** -/
theorem main : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg D)) (ratR.add ratR.one (ratR.neg D))) (ratR.mul (Tr n v s t a b L P N d w1 l1 k) (Tr n v s t a b L P N d w1 l1 k)))
    (ratR.mul (pk (Cw M) n) (Hs n v s t a b L P N d w1 l1 k)) := by
  have up : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg D)) (ratR.add ratR.one (ratR.neg D))) (Zz n v s t a b L P N d w1 l1 M k)) (ratR.mul (pk (CellPick.pkM (M + 7)) n) (Hs n v s t a b L P N d w1 l1 k)) :=
    SliceEnd.main n v s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E Dd hq hx M k hE hE' hD θ τ c κ K0 q η D θ0 τ0 c0 hτ hc hκ κ1 hK q0 hq4 η0 hη hT D1
  have hM : M + 7 + 4 ≤ Dd := Nat.le_trans (Nat.le_trans (by lib_nat_le) (Nat.add_le_add_right (Nat.le_add_right (M + 2) (3 * E)) 9)) hD
  have tW := SliceTK.tk_W n v s t _ _ (SliceTK.tk_po n 4 _ (SliceTK.tk_ax n a b L P) (cof (Mx a b L P) (N + d))) (wn w1 v) (ln l1 v)
  have lo : ratO.le (ratR.mul (pk (mu1 w1 l1 M) n) (ratR.mul (Tr n v s t a b L P N d w1 l1 k) (Tr n v s t a b L P N d w1 l1 k))) (Zz n v s t a b L P N d w1 l1 M k) :=
    WeightLow.low2 w1 l1 Dd w11 w0 hq hx M E hD (dgr a b L P (N + d) + dgr a b L P (N + d)) (Nat.le_trans (by lib_nat_le) hE) n 0 _
    (pn_dia n (wn w1 n) (ln l1 n) (dgr a b L P (N + d)) _ tW (k + k + 1))
  have D0 := to_sub ratR ratO _ _ D1
  have H0 : ratO.le ratR.zero (Hs n v s t a b L P N d w1 l1 k) := I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (fun p => I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (fun q => TwistGap.sq0 ratR ratO _))
  have pp : ratO.le ratR.zero (CellPick.pkM (M + 7)) := ratO.le_trans _ _ _ (CellPick.be_nn (M + 7) (unG ratR).on) (CellPick.be_pk (M + 7) _)
  have r := pk_mo _ _ pp (rat w1 l1 Dd hx M hM) n
  rw [pk_mul] at r
  have m := pk_p _ (mu_pos w1 l1 Dd w0 hx M hM) n
  refine ratO.pos_cancel _ _ (pk (mu1 w1 l1 M) n) m.1 m.2 ?_
  have c1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ D0 D0) (to_sub ratR ratO _ _ lo)
  have c2 := ratO.mul_nonneg _ _ H0 (to_sub ratR ratO _ _ r)
  have c3 := to_sub ratR ratO _ _ up
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ c1 (nn_add ratR ratO _ _ c2 c3)) ?_
  generalize Tr n v s t a b L P N d w1 l1 k = x1
  generalize Hs n v s t a b L P N d w1 l1 k = x2
  generalize Zz n v s t a b L P N d w1 l1 M k = x3
  generalize pk (mu1 w1 l1 M) n = x4
  generalize pk (Cw M) n = x5
  generalize pk (CellPick.pkM (M + 7)) n = x6
  lib_ring

end

end BoxLoss

#print axioms BoxLoss.rat
#print axioms BoxLoss.main
