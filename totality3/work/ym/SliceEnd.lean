/-
  ym/SliceEnd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 43): the loss of a lattice slice with the time links
  summed; the moves, the mean cost and the average of the weight are no longer hypotheses.
  n links of SU(2) and v vertices in the slice, V = E_(N+d)(M_a + action), T = 2 k + 2 steps, β the product of the weights be (M+7).
  Numbers to choose: the size θ of the small displacements; the bound c of the second difference of the action for displacements of size θ
  with steps of size θ²/(2T²); κ from ym/TrunStep; K₀ ≥ E_(N+d)(2 M_a); η from ym/FarWeight.
    mv        the moves: the path of ym/HalfPath for small displacements, one jump for the others
    main      **(1 - D)² Z ≤ (504 · 4^(M+7))^n Σ_p Σ_q W^T(p,q)² when T ((κ - 1) + (K₀² - 1) K₀⁴ n η) ≤ D ≤ 1**
  What remains are inequalities between numbers.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.DiagComp
import ym.FarWeight

namespace SliceEnd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum RectStokes GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PushPoly PolyLoss
open InvLoss (di)
open CellMean (nu pk pk_le)
open GaugeProj (W)
open GaugeAct GaugeMid TrunStep SlicePath SliceLoss
open SU2Char (cN)
open FarWeight (B La B_nn B_pn La_nn La_pn La_I)

/-! ## the parameter of the path -/

/-- min r T -/
def cl : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | T + 1, r + 1 => cl T r + 1
theorem cl0 : ∀ T, cl T 0 = 0
  | 0 => rfl
  | _ + 1 => rfl
theorem clT : ∀ T, cl T T = T
  | 0 => rfl
  | T + 1 => congrArg Nat.succ (clT T)
theorem cl_le : ∀ T r, cl T r ≤ T
  | 0, _ => Nat.le_refl 0
  | T + 1, 0 => Nat.zero_le (T + 1)
  | T + 1, r + 1 => Nat.succ_le_succ (cl_le T r)
theorem cl_s : ∀ T r, cl T (r + 1) = cl T r ∨ cl T (r + 1) = cl T r + 1
  | 0, _ => Or.inl rfl
  | T + 1, 0 => Or.inr (congrArg Nat.succ (cl0 T))
  | T + 1, r + 1 => by
    cases cl_s T r with
    | inl h => exact Or.inl (congrArg Nat.succ h)
    | inr h => exact Or.inr (congrArg Nat.succ h)

/-- the inverse of T + 1 -/
def ir (T : Nat) : Q := CellPick.iv T
/-- the parameter after r of T + 1 steps -/
def st (T r : Nat) : Q := ratR.mul (cN ratR (cl (T + 1) r)) (ir T)

theorem st0 (T : Nat) : st T 0 = ratR.zero := by
  show ratR.mul ratR.zero (ir T) = ratR.zero
  lib_ring
theorem stT (T : Nat) : st T (T + 1) = ratR.one := by
  unfold st
  rw [clT]
  exact CellPick.iv_e T
theorem st_nn (T r : Nat) : ratO.le ratR.zero (st T r) := ratO.mul_nonneg _ _ (CellPick.cn_nn _) (CellPick.iv0 T)
theorem st_1 (T r : Nat) : ratO.le (st T r) ratR.one := by
  rw [← CellPick.iv_e T]
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (CellPick.iv0 T) (to_sub ratR ratO _ _ (CellPick.cn_le _ _ (cl_le (T + 1) r)))) ?_
  show ratR.add (ratR.mul (cN ratR (T + 1)) (CellPick.iv T)) (ratR.neg (ratR.mul (cN ratR (cl (T + 1) r)) (CellPick.iv T))) = _
  generalize cN ratR (T + 1) = a
  generalize cN ratR (cl (T + 1) r) = b
  generalize CellPick.iv T = c
  lib_ring

/-- one step -/
theorem st_d (T r : Nat) : ratO.le (ratR.mul (ratR.add (st T r) (ratR.neg (st T (r + 1)))) (ratR.add (st T r) (ratR.neg (st T (r + 1))))) (ratR.mul (ir T) (ir T)) := by
  unfold st
  cases cl_s (T + 1) r with
  | inl h =>
    rw [h]
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (SphPos.sq0 (ir T))
    generalize cN ratR (cl (T + 1) r) = a
    lib_ring
  | inr h =>
    rw [h]
    refine R2aAbs.leq ratR ratO _ _ ?_
    show ratR.mul (ratR.add _ (ratR.neg (ratR.mul (ratR.add ratR.one (cN ratR (cl (T + 1) r))) (ir T)))) (ratR.add _ (ratR.neg (ratR.mul (ratR.add ratR.one (cN ratR (cl (T + 1) r))) (ir T)))) = _
    generalize cN ratR (cl (T + 1) r) = a
    lib_ring

/-! ## the moves -/

/-- the jump -/
def jp (n : Nat) (g : Cf ratR n) : Nat → Cf ratR n
  | 0 => (cfG ratR n).on
  | _ + 1 => g
/-- the moves towards g in T + 1 steps -/
def mv (θ : Q) (n T : Nat) (g : Cf ratR n) (r : Nat) : Cf ratR n := cond (smb θ n g) (pth n g (st T r)) (jp n g r)

theorem mv0 (θ : Q) (n T : Nat) (g : Cf ratR n) : mv θ n T g 0 = (cfG ratR n).on := by
  unfold mv
  cases smb θ n g with
  | true =>
    show pth n g (st T 0) = _
    rw [st0]
    exact pth0 n g
  | false => rfl

theorem mvT (θ : Q) (n T : Nat) (g : Cf ratR n) : mv θ n T g (T + 1) = g := by
  unfold mv
  cases h : smb θ n g with
  | true =>
    show pth n g (st T (T + 1)) = _
    rw [stT]
    exact pth1 θ n g (smb_t θ n g h)
  | false => rfl

theorem mv_two (θ τ : Q) (n T : Nat) (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir T) (ir T))) (ratR.add τ τ)) (τ0 : ratO.le ratR.zero τ) (g : Cf ratR n) (h : smb θ n g = true) (r : Nat) :
    Two n θ τ (mv θ n T g r) (mv θ n T g (r + 1)) := by
  unfold mv
  rw [h]
  refine two n g θ τ (st T r) (st T (r + 1)) (smb_t θ n g h) (st_nn T r) (st_1 T r) (st_nn T _) (st_1 T _) (ratO.le_trans _ _ _ ?_ hτ) τ0
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 θ) (to_sub ratR ratO _ _ (st_d T r))) ?_
  generalize ratR.mul (ratR.add (st T r) (ratR.neg (st T (r + 1)))) (ratR.add (st T r) (ratR.neg (st T (r + 1)))) = a
  generalize ratR.mul (ir T) (ir T) = b
  lib_ring

/-! ## the real parts -/

theorem w_cj (e g : H4 Q) : (qm ratR (qm ratR e g) (qc ratR e)).w = ratR.mul (qn ratR e) g.w := by
  cases e with | mk a u =>
  cases u
  cases g with | mk b x =>
  cases x
  dsimp only [qn, qm, qc, nr, dot, ad, ng, sc, cr]
  lib_ring
theorem w_sw (e g : H4 Q) : (qm ratR (qc ratR e) g).w = (qm ratR e (qc ratR g)).w := by
  cases e with | mk a u =>
  cases u
  cases g with | mk b x =>
  cases x
  dsimp only [qm, qc, dot, ng]
  lib_ring
theorem w_rv (e g : H4 Q) : (qm ratR (qc ratR g) e).w = (qm ratR e (qc ratR g)).w := by
  cases e with | mk a u =>
  cases u
  cases g with | mk b x =>
  cases x
  dsimp only [qm, qc, dot, ng]
  lib_ring

theorem sm_cj (θ : Q) (n v : Nat) (t : Nat → Nat) (h : Cf ratR v) (g : Cf ratR n) : smb θ n (SliceTK.cj n v t h g) = smb θ n g := by
  refine smb_c θ n _ _ (fun l _ => ?_)
  unfold SliceTK.cj
  rw [vl_mu, vl_mu, vl_iv, w_cj, vl_un, ratR.one_mul]
theorem sm_1 (θ : Q) (n : Nat) (p q : Cf ratR n) : smb θ n ((cfG ratR n).mu ((cfG ratR n).iv p) q) = smb θ n ((cfG ratR n).mu p ((cfG ratR n).iv q)) := by
  refine smb_c θ n _ _ (fun l _ => ?_)
  rw [vl_mu, vl_mu, vl_iv, vl_iv]
  exact w_sw _ _
theorem sm_2 (θ : Q) (n : Nat) (p q : Cf ratR n) : smb θ n ((cfG ratR n).mu ((cfG ratR n).iv q) p) = smb θ n ((cfG ratR n).mu p ((cfG ratR n).iv q)) := by
  refine smb_c θ n _ _ (fun l _ => ?_)
  rw [vl_mu, vl_mu, vl_iv]
  exact w_rv _ _

/-- the average of a bounded function -/
theorem av_le {A : Type} (u : A → Q) (m : List A) (U : sm ratR u m = ratR.one) (u0 : ∀ h, ratO.le ratR.zero (u h)) (f : A → Q) (C : Q) (h : ∀ x, ratO.le (f x) C) : ratO.le (I ratR u m f) C := by
  refine ratO.le_trans _ _ _ (I_mo ratR ratO u m u0 f (fun _ => ratR.mul C ratR.one) (fun x => ratO.le_trans _ _ _ (h x) (R2aAbs.leq ratR ratO _ _ (by lib_ring)))) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [I_c]
  have e : I ratR u m (fun _ => ratR.one) = ratR.one := (sm_cg ratR _ _ (fun x => by rw [ratR.mul_comm, ratR.one_mul]) m).trans U
  rw [e]
  lib_ring

theorem fin (S c z e y D : Q) (h1 : ratO.le S (ratR.mul c z)) (h2 : ratO.le z (ratR.mul e y)) (h3 : ratO.le (ratR.mul c e) D) (y0 : ratO.le ratR.zero y) (c0 : ratO.le ratR.zero c) : ratO.le S (ratR.mul D y) :=
  of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h1) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ h2)) (ratO.mul_nonneg _ _ y0 (to_sub ratR ratO _ _ h3)))) (by lib_ring)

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

/-- the power sum Z of the diagonal with the weight -/
def Zz : Q := I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (B M n 0 g) (au ratR (cfG ratR n) (wn w1 n) (ln l1 n) (di ratR (wn w1 n) (ln l1 n) (Wt n v s t a b L P (N + d) w1 l1) (k + k + 1)) g))

include hL hP a0 b0 hN w0 w11 hq hx hE hE' hD θ0 τ0 c0 hτ hc hκ κ1 hK q0 hq4 η0 hη hT D1 in
/-- **the loss of the slice, with numbers as the only hypotheses** -/
theorem main : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg D)) (ratR.add ratR.one (ratR.neg D))) (Zz n v s t a b L P N d w1 l1 M k))
    (ratR.mul (pk (CellPick.pkM (M + 7)) n) (I ratR (wn w1 n) (ln l1 n) (fun p => I ratR (wn w1 n) (ln l1 n) (fun q =>
      ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) p q) (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) p q))))) := by
  have ED : E ≤ Dd := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E Dd ED f hf)
  have b7 := CellPick.be_nn (M + 7)
  have cub : ∀ i, CellCube.OneCub w1 l1 (fun _ => CellPick.be (M + 7)) E i := fun i => CellPick.pick w1 l1 Dd w11 hq hx (M + 2) E i hD
  have ε0 := to_sub ratR ratO _ _ κ1
  obtain ⟨x1, x2⟩ := ve_bd n a b L P a0 b0 (N + d) (cfG ratR n).on (cfG ratR n).on
  have K1 : ratO.le ratR.one K0 := ratO.le_trans _ _ _ x1 (ratO.le_trans _ _ _ x2 hK)
  have K00 := ratO.le_trans _ _ _ one_nn K1
  have κ0 : ratO.le ratR.zero (ratR.add (ratR.mul K0 K0) (ratR.neg ratR.one)) :=
    ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ K00 (to_sub ratR ratO _ _ K1)) (to_sub ratR ratO _ _ K1)) (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  have U := wn_one w1 l1 w11 v
  have H := conf w1 l1 E hqE n
  have hv := conf w1 l1 E hqE v
  have u0 := wn_nn w1 w0 v
  -- the cost of a pair
  let dd : Cf ratR n × Cf ratR n → Q := fun p => cond (smb θ n ((cfG ratR n).mu p.1 ((cfG ratR n).iv p.2))) (ratR.add κ (ratR.neg ratR.one)) (ratR.add (ratR.mul K0 K0) (ratR.neg ratR.one))
  have dd0 : ∀ p, ratO.le ratR.zero (dd p) := fun p => by
    show ratO.le ratR.zero (cond _ _ _)
    cases smb θ n ((cfG ratR n).mu p.1 ((cfG ratR n).iv p.2)) with
    | true => exact ε0
    | false => exact κ0
  -- the weight with the cost
  let β' : Cf ratR n → Q := fun g => ratR.add (ratR.mul (ratR.add κ (ratR.neg ratR.one)) (B M n 0 g)) (ratR.mul (ratR.add (ratR.mul K0 K0) (ratR.neg ratR.one)) (La M q n 0 g))
  have hb' : PN (M + 11) n β' := pn_ad _ n _ _ (pn_sc _ n _ _ (B_pn M n 0)) (pn_sc _ n _ _ (La_pn M q n 0))
  have Sl := SliceTK.sl n v s t a b L P hL hP (cof (Mx a b L P) (N + d)) β' (M + 11) hb' (wn w1 n) (ln l1 n) E hE H (wn w1 v) (ln l1 v) E hE' U hv (k + k + 1)
  have mean := CostMean.mean ratR ratO (cfG ratR n) (asC n) (wn w1 n) (ln l1 n) (Ve n a b L P (N + d)) (B M n 0) β' (k + k + 1) (wn w1 v) (ln l1 v) (ga v n s t)
    IntBox.one_nn' (wn_nn w1 w0 n) u0 (ve_nn n a b L P a0 b0 (N + d)) Sl.1 Sl.2.2.2.1 dd (fun i _ _ _ => dd i.1) (fun _ _ _ _ => rfl)
    (fun p => FarWeight.split M q q0 θ hq4 n 0 _ _ ε0 κ0 ((cfG ratR n).mu p.1 ((cfG ratR n).iv p.2)))
  -- the kernel between 1 and K0
  have W1 : ∀ x y, ratO.le ratR.one (Wt n v s t a b L P (N + d) w1 l1 x y) := fun x y => by
    have e : I ratR (wn w1 v) (ln l1 v) (fun _ => ratR.one) = ratR.one := (sm_cg ratR _ _ (fun x => by rw [ratR.mul_comm, ratR.one_mul]) (ln l1 v)).trans U
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ e.symm) ?_
    exact I_mo ratR ratO _ _ u0 _ _ (fun h => (ve_bd n a b L P a0 b0 (N + d) x (ga v n s t h y)).1)
  have WK : ∀ x y, ratO.le (Wt n v s t a b L P (N + d) w1 l1 x y) K0 := fun x y =>
    av_le (wn w1 v) (ln l1 v) U u0 _ K0 (fun h => ratO.le_trans _ _ _ (ve_bd n a b L P a0 b0 (N + d) x (ga v n s t h y)).2 hK)
  have cost := DiagComp.cost ratR ratO (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) K0 IntBox.one_nn' (wn_nn w1 w0 n) K00 W1 WK (cfG ratR n) (k + k)
    (B M n 0) β' (La M q n 0) (B_nn M n 0) (La_nn M q q0 n 0) _ _ (ratR.mul (cN ratR n) η) κ0 (ratO.mul_nonneg _ _ (CellPick.cn_nn n) η0) (fun g => ratO.le_refl _)
    (La_I M q w1 l1 Dd w0 hx (Nat.le_trans (Nat.le_trans (by lib_nat_le) hE) ED) η hη η0 n 0)
  have Z0 : ratO.le ratR.zero (Zz n v s t a b L P N d w1 l1 M k) := I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (fun g => ratO.mul_nonneg _ _ (B_nn M n 0 g)
    (I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (fun u => ratO.mul_nonneg _ _
      (pow_nn ratR ratO _ _ _ (wn_nn w1 w0 n) (fun x y => ratO.le_trans _ _ _ one_nn (W1 x y)) _ _ _) (pow_nn ratR ratO _ _ _ (wn_nn w1 w0 n) (fun x y => ratO.le_trans _ _ _ one_nn (W1 x y)) _ _ _))))
  refine SliceLoss.main n v s t a b L P hL hP a0 b0 (N + d) w1 l1 w0 w11 E hqE (fun _ => CellPick.be (M + 7)) (M + 11) hE hE' (fun _ => FarWeight.pd_b7 M) (fun _ => b7) cub k
    (fun i r => mv θ n (k + k + 1) (SliceTK.cj n v t i.2.1 ((cfG ratR n).mu ((cfG ratR n).iv i.1.1) i.1.2)) r)
    (fun i r => mv θ n (k + k + 1) (SliceTK.cj n v t i.2.2 ((cfG ratR n).mu ((cfG ratR n).iv i.1.2) i.1.1)) r)
    (fun i => mv0 θ n _ _) (fun i => mv0 θ n _ _) (fun i => ?_) (fun i => ?_) (fun i _ _ _ => dd i.1) (fun i _ _ _ => dd0 i.1) (fun i r x y => ?_) D D1 ?_ _ (fun p q => ?_)
  · rw [Nat.zero_add]
    exact mvT θ n (k + k + 1) _
  · rw [Nat.zero_add]
    exact mvT θ n (k + k + 1) _
  · -- one step
    cases h : smb θ n ((cfG ratR n).mu i.1.1 ((cfG ratR n).iv i.1.2)) with
    | true =>
      have e1 : dd i.1 = ratR.add κ (ratR.neg ratR.one) := by
        show cond _ _ _ = _
        rw [h]
        rfl
      exact TrunStep.hs2 n a b L P a0 b0 N d hN θ τ c κ θ0 c0 hc hκ κ1 _ _ _ _ (mv_two θ τ n _ hτ τ0 _ ((sm_cj θ n v t _ _).trans ((sm_1 θ n _ _).trans h)) r)
        (mv_two θ τ n _ hτ τ0 _ ((sm_cj θ n v t _ _).trans ((sm_2 θ n _ _).trans h)) r) (fun _ _ _ => dd i.1) r x y e1
    | false =>
      have e1 : dd i.1 = ratR.add (ratR.mul K0 K0) (ratR.neg ratR.one) := by
        show cond _ _ _ = _
        rw [h]
        rfl
      unfold PathMean.g V2
      show ratO.le (ratR.mul (ratR.mul (ex0 (ratR.neg (dd i.1))) _) (ratR.mul (ex0 (ratR.neg (dd i.1))) _)) _
      rw [e1]
      have cr := crude n a b L P a0 b0 (N + d) K0 hK
      exact pair _ _ _ _ _ _ _ κ0 (ratO.mul_nonneg _ _ (ve_nn n a b L P a0 b0 (N + d) _ _) (ve_nn n a b L P a0 b0 (N + d) _ _)) (cr _ _ _ _ _ _) (cr _ _ _ _ _ _)
  · -- the mean cost
    exact fin _ _ _ _ _ _ mean cost hT Z0 (CellPick.cn_nn _)
  · -- the average of the weight
    exact av_le (wn w1 v) (ln l1 v) U u0 _ _ (fun h => pk_le (fun _ => CellPick.be (M + 7)) (fun _ => b7) _ (fun _ => CellPick.be_pk (M + 7)) n 0 _)

end

end SliceEnd

#print axioms SliceEnd.mvT
#print axioms SliceEnd.mv_two
#print axioms SliceEnd.sm_cj
#print axioms SliceEnd.main
