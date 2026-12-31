/-
  ym/BlockFib — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47e-2): the condition on the blocks of a slice from the
  loss at one value of the holonomies.
  Notation of ym/BlockMove; t(x) is the trace of the block at x, D(x) = h(x,x), T = 2 k + 2 steps.
    far_pk    the weight B is at most η times its largest value away from the small configurations, η near (q/4)^(M+7), q < 4
    cs        h(x,x')² ≤ D(x) D(x') for the slice (ym/BlockCS)
    OneHol    t(x)² ≤ c₀ D(x) for every x: **open, with c₀ a power of the coupling and of the side**
    pair      the same for one pair of values, with the inequality at these two values only
    main      **OneHol gives HolLoss.SliceFib with the constant c when c₀ ρ κ^(2T) ≤ c (small displacements: ym/BlockMove, ym/BlockEnds) and
              η K₀^(2T) ≤ c (the others: h ≥ 1 and t ≤ K₀^T)**
  As log K₀ is of the order of the coupling times the volume, M is a power of the coupling, the side and T (an estimate): this is the
  version with powers of the side, not Band0.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BlockCS
import ym.BlockEnds
import ym.FarWeight
import ym.HaarGenS

namespace BlockFib

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SlicePath SliceLoss SliceEnd MoveLocal BlockMove BlockEnds
open SU2Char (cN)
open FlatLoss (join V')
open HolLoss (Wp V0 SliceFib)
open HolMove (kk kk_nn)
open FarWeight (B)
open CellMean (pk)
open CellPick (pkM be be_nn be_pk)

/-! ## the weight away from the small configurations -/

section
variable (M : Nat) (q t η : Q) (q0 : ratO.le ratR.zero q) (hq : ratR.mul (ratR.add (cN ratR 4) (ratR.mul t t)) q = cN ratR 16)
  (η0 : ratO.le ratR.zero η) (hη : ratO.le (ratR.mul (HaarChi.pw q (M + 7)) (pkM 0)) (ratR.mul η (pkM (M + 7))))

theorem B_pk (n i : Nat) (g : Cf ratR n) : ratO.le (B M n i g) (pk (pkM (M + 7)) n) :=
  CellMean.pk_le (fun _ => be (M + 7)) (fun _ => be_nn (M + 7)) (pkM (M + 7)) (fun _ => be_pk (M + 7)) n i g
theorem pk_nn (n : Nat) : ratO.le ratR.zero (pk (pkM (M + 7)) n) := ratO.le_trans _ _ _ (FarWeight.B_nn M n 0 (cfG ratR n).on) (B_pk M n 0 _)

include q0 hq η0 hη in
theorem far_pk : ∀ (n i : Nat) (g : Cf ratR n), smb t n g = false → ratO.le (B M n i g) (ratR.mul η (pk (pkM (M + 7)) n))
  | 0, _, _, h => nomatch h
  | n + 1, i, g, h => by
    show ratO.le (ratR.mul (be (M + 7) g.1) (B M n (i + 1) g.2)) (ratR.mul η (ratR.mul (pkM (M + 7)) (pk (pkM (M + 7)) n)))
    have p0 := pk_nn M n
    cases e : s1b t g.1.1 with
    | false =>
      have f := WeightMass.far q q0 g.1 (FarWeight.tr_q q t hq g.1 e) 0 (M + 7)
      rw [Nat.zero_add] at f
      have f1 := ratO.mul_nonneg _ _ (FarWeight.pw_nn q q0 (M + 7)) (to_sub ratR ratO _ _ (be_pk 0 g.1))
      have f2 : ratO.le (be (M + 7) g.1) (ratR.mul η (pkM (M + 7))) := ratO.le_trans _ _ _ f (ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ f1 (by lib_ring)) hη)
      refine ratO.le_trans _ _ _ (PlaqMove.mul_sq ratR ratO _ _ _ _ (be_nn (M + 7) g.1) p0 f2 (B_pk M n (i + 1) g.2)) (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _))
    | true =>
      have h' : smb t n g.2 = false := by
        unfold SlicePath.smb at h
        rw [e] at h
        exact h
      have r := far_pk n (i + 1) g.2 h'
      refine ratO.le_trans _ _ _ (PlaqMove.mul_sq ratR ratO _ _ _ _ (be_nn (M + 7) g.1) (ratO.mul_nonneg _ _ η0 p0) (be_pk (M + 7) g.1) r) (R2aAbs.leq ratR ratO _ _ ?_)
      generalize pkM (M + 7) = x
      generalize pk x n = y
      lib_ring
end

/-! ## small displacements of the closing links -/

theorem s1_on (θ : Q) (θ0 : ratO.le ratR.zero θ) (θ1 : θ ≠ ratR.zero) : s1b θ (qo ratR) = true := by
  cases e : s1b θ (qo ratR) with
  | true => rfl
  | false =>
    have a := s1b_f θ (qo ratR) e
    have b : ratO.le (ratR.mul θ θ) ratR.zero := by
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (SphPos.sq0 θ)) ?_
      show ratR.add ratR.zero (ratR.neg (ratR.mul θ θ)) = ratR.add (ratR.add (ratR.mul (cN ratR 4) (ratR.add ratR.one (ratR.neg ratR.one))) (ratR.neg (ratR.mul (ratR.mul θ θ) (ratR.add ratR.one ratR.one)))) (ratR.mul θ θ)
      generalize cN ratR 4 = z
      lib_ring
    exact absurd (ratO.pos_mul_eq_zero θ θ θ0 θ1 (ratO.le_antisymm _ _ b (SphPos.sq0 θ))) θ1

section
variable (θ : Q) (o1 : s1b θ (qo ratR) = true)
include o1

theorem smb_on : ∀ n, smb θ n (cfG ratR n).on = true
  | 0 => rfl
  | n + 1 => by
    show cond (s1b θ (qo ratR)) (smb θ n (cfG ratR n).on) false = true
    rw [o1]
    exact smb_on n
theorem smb_l (n : Nat) (y : Cf ratR n) : ∀ m, smb θ (n + m) (join n m (cfG ratR m).on y) = smb θ n y
  | 0 => rfl
  | m + 1 => by
    show cond (s1b θ (qo ratR)) (smb θ (n + m) (join n m (cfG ratR m).on y)) false = _
    rw [o1]
    exact smb_l n y m
theorem smb_r (n : Nat) : ∀ (j : Nat) (g : Cf ratR j), smb θ (n + j) (join n j g (cfG ratR n).on) = smb θ j g
  | 0, _ => smb_on θ o1 n
  | j + 1, g => by
    show cond (s1b θ g.1.1) (smb θ (n + j) (join n j g.2 (cfG ratR n).on)) false = cond (s1b θ g.1.1) (smb θ j g.2) false
    rw [smb_r n j g.2]
theorem smb_gj (n j m : Nat) (g : Cf ratR j) : smb θ (n + j + m) (gj n j m g) = smb θ j g := (smb_l θ o1 (n + j) _ m).trans (smb_r θ o1 n j g)
end

theorem smb_iv (θ : Q) (j : Nat) (g : Cf ratR j) : smb θ j ((cfG ratR j).iv g) = smb θ j g := smb_c θ j _ _ (fun l _ => by
  rw [vl_iv]
  rfl)

/-! ## the slice -/

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)

/-- the trace of the block at x -/
def tb (x : Cf ratR j) : Q := FibLoss.dg ratR (wn w1 n) (ln l1 n) (V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k))) x

include hL hP a0 b0 w0 w11 hq hE hE' in
/-- **the inequality of Cauchy and Schwarz between the blocks of the slice** -/
theorem cs (x x' : Cf ratR j) : ratO.le (ratR.mul (hb v n j m s t a b L P N d w1 l1 k x x') (hb v n j m s t a b L P N d w1 l1 k x x'))
    (ratR.mul (hb v n j m s t a b L P N d w1 l1 k x x) (hb v n j m s t a b L P N d w1 l1 k x' x')) := by
  have sy := (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + d) w1 l1 w0 w11 E hq hE hE' k).1
  have W0 : ∀ p q, ratO.le ratR.zero (pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (ln l1 (n + j + m)) k p q) := pow_nn ratR ratO _ _ _ (wn_nn w1 w0 _)
    (fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 (N + d) _ _)) k
  have e : ∀ p q, pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (ln l1 (n + j + m)) (k + k + 1) p q =
      BlockCS.Mk ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (ln l1 (n + j + m)) k) p q := fun p q => by
    refine (PowSym.sg ratR _ _ _ k k p q).trans (I_cg ratR _ _ _ _ (fun z => ?_))
    rw [sy z q]
  have hE2 : ∀ x x' : Cf ratR j, hb v n j m s t a b L P N d w1 l1 k x x' = BlockCS.hh ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (wn w1 n) (ln l1 n)
      (pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (ln l1 (n + j + m)) k)
      (fun y => join (n + j) m (cfG ratR m).on (join n j x y)) (fun y => join (n + j) m (cfG ratR m).on (join n j x' y)) := fun x x' =>
    I_cg ratR _ _ _ _ (fun y => I_cg ratR _ _ _ _ (fun y' => congrArg (fun z => ratR.mul z z) (e _ _)))
  rw [hE2, hE2, hE2]
  exact BlockCS.main ratR ratO _ _ _ _ _ rtQ IntBox.one_nn' (wn_nn w1 w0 _) (wn_nn w1 w0 n) W0 _ _

variable (K0 : Q) (hK : ratO.le (ExpGain.ex (N + d) (ratR.add (Mx a b L P) (Mx a b L P))) K0)

include a0 b0 w0 w11 hK in
/-- the trace of a block -/
theorem tb_bd (x : Cf ratR j) : ratO.le ratR.one (tb v n j m s t a b L P N d w1 l1 k x) ∧ ratO.le (tb v n j m s t a b L P N d w1 l1 k x) (kk ratR K0 (k + k + 1)) := by
  have Uv := wn_one w1 l1 w11 v
  have Un' := wn_one w1 l1 w11 n
  have p := pow_bd (wn w1 (n + j + m)) (ln l1 (n + j + m)) (wn_nn w1 w0 _) (wn_one w1 l1 w11 _) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) K0
    (fun x y => av_ge (wn w1 v) (ln l1 v) (wn_nn w1 w0 v) Uv _ (fun h => (ve_bd (n + j + m) a b L P a0 b0 (N + d) x (ga v (n + j + m) s t h y)).1))
    (fun x y => av_le (wn w1 v) (ln l1 v) Uv (wn_nn w1 w0 v) _ K0 (fun h => ratO.le_trans _ _ _ (ve_bd (n + j + m) a b L P a0 b0 (N + d) x (ga v (n + j + m) s t h y)).2 hK)) (k + k + 1)
  exact ⟨av_ge _ _ (wn_nn w1 w0 n) Un' _ (fun y => (p _ _).1), av_le _ _ Un' (wn_nn w1 w0 n) _ _ (fun y => (p _ _).2)⟩

/-- **the loss at one value of the holonomies (open: with c₀ a power of the coupling and of the side)** -/
def OneHol (c0 : Q) : Prop := ∀ x : Cf ratR j, ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x)) (ratR.mul c0 (hb v n j m s t a b L P N d w1 l1 k x x))

variable (θ τ τ' c c' κ : Q) (θ0 : ratO.le ratR.zero θ) (θ1 : θ ≠ ratR.zero) (τ0 : ratO.le ratR.zero τ) (τ0' : ratO.le ratR.zero τ') (c0 : ratO.le ratR.zero c) (c0' : ratO.le ratR.zero c')
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add τ τ))
  (hτ' : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir k) (ir k))) (ratR.add τ' τ'))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (rk m j) L) (ct (rp (rk m j)) P)) c)
  (hc' : ratO.le (FlatStep.cs ratR a b τ' θ (ct (rk m j) L) (ct (rp (rk m j)) P)) c')
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ))
  (hκ' : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c')) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ0 : ratO.le ratR.zero κ)
  (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (e : Nat)
  (hρ : ratO.le (ratR.mul (SemiConv.pw ratR (ratR.mul (kk ratR κ (k + k + 1)) (kk ratR κ (k + k + 1))) (SemiConv.tri (2 ^ e))) (ratR.mul (kk ratR K0 (k + k + 1)) (kk ratR K0 (k + k + 1)))) (SemiConv.pw ratR ρ (2 ^ e)))
  (M : Nat) (q η : Q) (q0 : ratO.le ratR.zero q) (hq4 : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) q = cN ratR 16)
  (η0 : ratO.le ratR.zero η) (hη : ratO.le (ratR.mul (HaarChi.pw q (M + 7)) (pkM 0)) (ratR.mul η (pkM (M + 7))))

include hL hP a0 b0 hN w0 w11 hq hE hE' hK θ0 θ1 τ0 τ0' c0 c0' hτ hτ' hc hc' hκ hκ' κ0 ρ0 hρ q0 hq4 η0 hη in
/-- **the condition on the blocks at one pair of values** -/
theorem pair (C0 C : Q) (nC0 : ratO.le ratR.zero C0) (x x' : Cf ratR j)
    (F1 : ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x)) (ratR.mul C0 (hb v n j m s t a b L P N d w1 l1 k x x)))
    (F2 : ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x') (tb v n j m s t a b L P N d w1 l1 k x')) (ratR.mul C0 (hb v n j m s t a b L P N d w1 l1 k x' x')))
    (near : ratO.le (ratR.mul C0 (ratR.mul ρ (ratR.mul (kk ratR κ (k + k + 1)) (kk ratR κ (k + k + 1))))) C)
    (far : ratO.le (ratR.mul η (ratR.mul (kk ratR K0 (k + k + 1)) (kk ratR K0 (k + k + 1)))) C) :
    ratO.le (ratR.mul (B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x')))
    (ratR.mul (ratR.mul C (pk (pkM (M + 7)) j)) (hb v n j m s t a b L P N d w1 l1 k x x')) := by
  have o1 := s1_on θ θ0 θ1
  have Bd := bd v n j m s t a b L P a0 b0 N d w1 l1 w0 w11 k K0 hK
  have Td := tb_bd v n j m s t a b L P a0 b0 N d w1 l1 w0 w11 k K0 hK
  have hn : ∀ y y', ratO.le ratR.zero (hb v n j m s t a b L P N d w1 l1 k y y') := fun y y' => ratO.le_trans _ _ _ one_nn (Bd y y').1
  have tn : ∀ y, ratO.le ratR.zero (tb v n j m s t a b L P N d w1 l1 k y) := fun y => ratO.le_trans _ _ _ one_nn (Td y).1
  have kn := kk_nn ratR ratO κ κ0 (k + k + 1)
  have p0 := pk_nn M j
  have tt := ratO.mul_nonneg _ _ (tn x) (tn x')
  show ratO.le (ratR.mul (B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x')))
    (ratR.mul (ratR.mul C (pk (pkM (M + 7)) j)) (hb v n j m s t a b L P N d w1 l1 k x x'))
  cases hs : smb θ j ((cfG ratR j).mu x ((cfG ratR j).iv x')) with
  | true =>
    have g1 : smb θ (n + j + m) (gj n j m ((cfG ratR j).mu ((cfG ratR j).iv x) x')) = true := (smb_gj θ o1 n j m _).trans ((sm_1 θ j x x').trans hs)
    have g2 : smb θ (n + j + m) (gj n j m ((cfG ratR j).iv ((cfG ratR j).mu ((cfG ratR j).iv x) x'))) = true :=
      (smb_gj θ o1 n j m _).trans ((smb_iv θ j _).trans ((sm_1 θ j x x').trans hs))
    have mv := blocks v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 _ g1 x
    have r1 := rho v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' θ τ' c' κ θ0 τ0' c0' hτ' hc' hκ' κ0 K0 hK ρ ρ0 e hρ _ g1 x
    have r2 := rho v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' θ τ' c' κ θ0 τ0' c0' hτ' hc' hκ' κ0 K0 hK ρ ρ0 e hρ _ g2 x
    rw [(cfG ratR j).can] at mv r1
    have z := FibMove.three ratR ratO rtQ HaarGenS.q_dec _ _ _ _ _ _ _ _ _ _ (hn x x) (hn x' x') (hn x x') (hn x _) (ratO.mul_nonneg _ _ kn kn) ρ0 nC0 mv
      (cs v n j m s t a b L P hL hP a0 b0 N d w1 l1 w0 w11 E hq k hE hE' x _) r1 r2 F1 F2
    have z1 : ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x')) (ratR.mul C (hb v n j m s t a b L P N d w1 l1 k x x')) := ratO.le_trans _ _ _ z (of_cert ratR ratO _ _ (ratR.mul (ratR.add C (ratR.neg (ratR.mul C0 (ratR.mul ρ (ratR.mul (kk ratR κ (k + k + 1)) (kk ratR κ (k + k + 1))))))) (hb v n j m s t a b L P N d w1 l1 k x x'))
      (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ near) (hn x x')) (by
        generalize ratR.mul C0 (ratR.mul ρ (ratR.mul (kk ratR κ (k + k + 1)) (kk ratR κ (k + k + 1)))) = y
        generalize hb v n j m s t a b L P N d w1 l1 k x x' = h
        exact (show ratR.add (ratR.mul C h) (ratR.neg (ratR.mul y h)) = ratR.mul (ratR.add C (ratR.neg y)) h by lib_ring)))
    refine ratO.le_trans _ _ _ (PlaqMove.mul_sq ratR ratO _ _ _ _ (FarWeight.B_nn M j 0 _) (ratO.le_trans _ _ _ tt z1) (B_pk M j 0 _) z1) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize pk (pkM (M + 7)) j = y
    generalize hb v n j m s t a b L P N d w1 l1 k x x' = h
    lib_ring
  | false =>
    have w := far_pk M q θ η q0 hq4 η0 hη j 0 _ hs
    have kn0 : ratO.le ratR.zero (kk ratR K0 (k + k + 1)) := ratO.le_trans _ _ _ (tn x) (Td x).2
    have t2 := PlaqMove.mul_sq ratR ratO _ _ _ _ (tn x) kn0 (Td x).2 (Td x').2
    have k2 := ratO.mul_nonneg _ _ kn0 kn0
    refine ratO.le_trans _ _ _ (PlaqMove.mul_sq ratR ratO _ _ _ _ (FarWeight.B_nn M j 0 _) k2 w t2) ?_
    have nC : ratO.le ratR.zero C := ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ η0 k2) far
    have a1 := ratO.mul_nonneg _ _ p0 (to_sub ratR ratO _ _ far)
    have a2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ nC p0) (to_sub ratR ratO _ _ (Bd x x').1)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a1 a2) ?_
    generalize pk (pkM (M + 7)) j = y
    generalize hb v n j m s t a b L P N d w1 l1 k x x' = h
    generalize ratR.mul (kk ratR K0 (k + k + 1)) (kk ratR K0 (k + k + 1)) = u
    lib_ring

include hL hP a0 b0 hN w0 w11 hq hE hE' hK θ0 θ1 τ0 τ0' c0 c0' hτ hτ' hc hc' hκ hκ' κ0 ρ0 hρ q0 hq4 η0 hη in
/-- **the condition on the blocks from the loss at one value of the holonomies** -/
theorem main (C0 C : Q) (nC0 : ratO.le ratR.zero C0) (F : OneHol v n j m s t a b L P N d w1 l1 k C0)
    (near : ratO.le (ratR.mul C0 (ratR.mul ρ (ratR.mul (kk ratR κ (k + k + 1)) (kk ratR κ (k + k + 1))))) C)
    (far : ratO.le (ratR.mul η (ratR.mul (kk ratR K0 (k + k + 1)) (kk ratR K0 (k + k + 1)))) C) :
    SliceFib v n j m s t a b L P (N + d) w1 l1 k M C := fun x x' =>
  pair v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' K0 hK θ τ τ' c c' κ θ0 θ1 τ0 τ0' c0 c0' hτ hτ' hc hc' hκ hκ' κ0 ρ ρ0 e hρ M q η q0 hq4 η0 hη
    C0 C nC0 x x' (F x) (F x') near far
end

end BlockFib

#print axioms BlockFib.far_pk
#print axioms BlockFib.smb_gj
#print axioms BlockFib.cs
#print axioms BlockFib.tb_bd
#print axioms BlockFib.pair
#print axioms BlockFib.main
