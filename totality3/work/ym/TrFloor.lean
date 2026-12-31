/-
  ym/TrFloor — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47l-3): the quadratic form of the kernel of a slice from
  below with the indicator of the configurations near 1.
  A link is near 1 when 4 (1 − re) ≤ t² (1 + re) (ym/SlicePath), un is the indicator that all links of a configuration are near 1,
  M₀ the bound of the action, 2 M₀ the largest exponent.
    word4    1 − re of a product of four unit quaternions is at most 4 times the sum of the four 1 − re
    ax_near  **at near configurations and near time links the action is at least M₀ − 16 t² M₀**
    form     **Σ_p Σ_q un(p) W(p,q) un(q) ≥ E_N(2 M₀ − 16 t² M₀) μ_v μ_n²**, μ_n the weight of the near configurations of n links
    mass     1 ≤ (2 · 48 (M+8)³)^n μ_n when the peaked polynomial of ym/FarWeight is small away from 1
  With ym/TrLow this bounds the trace of the slice from below by E(2 M₀)^T times a power of the coupling to the number of links times T.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TrLow

namespace TrFloor

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss GaugeAct
open TrunStep SliceLoss
open SlicePath (s1b s1b_t smb S1)
open CellMean (pk)
open BoxLoss (Cw)
open CellPick (pkM be be_nn be_pk)
open WeightLow (mu1)
open FlatStep (tp up pl)
open SU2Char (cN)

/-! ## near quaternions -/

theorem two_w (x y : H4 Q) (hx : qn ratR x = ratR.one) (hy : qn ratR y = ratR.one) (α β : Q) (h : ratO.le (ratR.add ratR.one (ratR.neg x.w)) α) (h' : ratO.le (ratR.add ratR.one (ratR.neg y.w)) β) :
    ratO.le (ratR.add ratR.one (ratR.neg (qm ratR x y).w)) (ratR.add (ratR.add α α) (ratR.add β β)) := by
  refine CurlMove.half ratR ratO _ _ ?_
  have z1 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (qn ratR x))) := by
    rw [hx]
    exact R2aAbs.leq ratR ratO _ _ (by lib_ring)
  have z2 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (qn ratR y))) := by
    rw [hy]
    exact R2aAbs.leq ratR ratO _ _ (by lib_ring)
  have a := to_sub ratR ratO _ _ h
  have b := to_sub ratR ratO _ _ h'
  have a4 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a a) (nn_add ratR ratO _ _ a a)
  have b4 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ b b) (nn_add ratR ratO _ _ b b)
  cases x with | mk p v =>
  cases v with | mk p1 p2 p3 =>
  cases y with | mk q u =>
  cases u with | mk q1 q2 q3 =>
  have s := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (SphPos.sq0 (ratR.add (ratR.add p q) (ratR.neg (ratR.add ratR.one ratR.one)))) (SphPos.sq0 (ratR.add p1 (ratR.neg q1))))
    (nn_add ratR ratO _ _ (SphPos.sq0 (ratR.add p2 (ratR.neg q2))) (SphPos.sq0 (ratR.add p3 (ratR.neg q3))))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s (nn_add ratR ratO _ _ z1 z2)) (nn_add ratR ratO _ _ a4 b4)) ?_
  dsimp only [qn, qm, nr, dot]
  lib_ring

theorem word4 (x y z u : H4 Q) (hx : qn ratR x = ratR.one) (hy : qn ratR y = ratR.one) (hz : qn ratR z = ratR.one) (hu : qn ratR u = ratR.one) (τ : Q)
    (h1 : ratO.le (ratR.add ratR.one (ratR.neg x.w)) τ) (h2 : ratO.le (ratR.add ratR.one (ratR.neg y.w)) τ)
    (h3 : ratO.le (ratR.add ratR.one (ratR.neg z.w)) τ) (h4 : ratO.le (ratR.add ratR.one (ratR.neg u.w)) τ) :
    ratO.le (ratR.add ratR.one (ratR.neg (qm ratR (qm ratR x y) (qm ratR z u)).w)) (ratR.mul (cN ratR 16) τ) := by
  have m := RectStokes.un_mul ratR
  refine ratO.le_trans _ _ _ (two_w _ _ (m _ _ hx hy) (m _ _ hz hu) _ _ (two_w x y hx hy τ τ h1 h2) (two_w z u hz hu τ τ h3 h4)) (R2aAbs.leq ratR ratO _ _ ?_)
  have e : cN ratR 16 = ratR.mul (cN ratR 4) (cN ratR 4) := SU2CharExp.cN_mul ratR 4 4
  rw [e, ratR.mul_assoc, SlicePath.c4, SlicePath.c4]

/-- a near link -/
theorem near_w (t : Q) (q : H4 Q) (hq : qn ratR q = ratR.one) (h : s1b t q = true) : ratO.le (ratR.add ratR.one (ratR.neg q.w)) (ratR.mul t t) := by
  have a : ratO.le (ratR.mul (cN ratR 4) (ratR.add ratR.one (ratR.neg q.w))) (ratR.mul (ratR.mul t t) (ratR.add ratR.one q.w)) := s1b_t t q h
  rw [SlicePath.c4] at a
  have b := ratO.mul_nonneg _ _ (SphPos.sq0 t) (wb q hq).2
  have c := SphPos.sq0 t
  refine CurlMove.half ratR ratO _ _ (CurlMove.half ratR ratO _ _ ?_)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) b) (nn_add ratR ratO _ _ c c)) ?_
  generalize ratR.mul t t = r
  generalize q.w = w
  lib_ring

theorem smb_vl (t : Q) : ∀ (n : Nat) (g : Cf ratR n), smb t n g = true → ∀ i, ratO.le (ratR.add ratR.one (ratR.neg (vl ratR n g i).w)) (ratR.mul t t)
  | 0, _, _, _ => ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by
      show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero
      lib_ring)) (SphPos.sq0 t)
  | n + 1, g, h, i => by
    unfold SlicePath.smb at h
    cases e : s1b t g.1.1 with
    | false =>
      rw [e] at h
      exact nomatch h
    | true =>
      rw [e] at h
      cases i with
      | zero => exact near_w t g.1.1 g.1.2 e
      | succ i => exact smb_vl t n g.2 h i

/-! ## the action at near configurations -/

theorem sm_low {A : Type} (f : A → Q) (κ : Q) : ∀ l : List A, (∀ x, x ∈ l → ratO.le (ratR.add ratR.one (ratR.neg (f x))) κ) →
    ratO.le (ratR.add (cN ratR l.length) (ratR.neg (ratR.mul (cN ratR l.length) κ))) (sm ratR f l)
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
      show ratR.add ratR.zero (ratR.neg (ratR.mul ratR.zero κ)) = ratR.zero
      lib_ring)
  | x :: l, h => by
    have a := to_sub ratR ratO _ _ (h x (List.Mem.head _))
    have i := to_sub ratR ratO _ _ (sm_low f κ l (fun y hy => h y (List.Mem.tail _ hy)))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a i) ?_
    show ratR.add (ratR.add (f x) (sm ratR f l)) (ratR.neg (ratR.add (ratR.add ratR.one (cN ratR l.length)) (ratR.neg (ratR.mul (ratR.add ratR.one (cN ratR l.length)) κ)))) = _
    generalize cN ratR l.length = z
    generalize sm ratR f l = s
    generalize f x = r
    lib_ring

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (θ : Q)

/-- the loss of the exponent -/
def dfc : Q := ratR.mul (cN ratR 16) (ratR.mul θ θ)

include hL hP a0 b0 in
/-- **the action at near configurations and near time links** -/
theorem ax_near (x y : Cf ratR n) (h : Cf ratR v) (hx : smb θ n x = true) (hy : smb θ n y = true) (hh : smb θ v h = true) :
    ratO.le (ratR.add (Mx a b L P) (ratR.neg (ratR.mul (Mx a b L P) (dfc θ)))) (ax ratR a b L P n x (ga v n s t h y)) := by
  have ux := vl_un ratR n
  have uh := vl_un ratR v h
  have uq : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have um := RectStokes.un_mul ratR
  have X := smb_vl θ n x hx
  have Y := smb_vl θ n y hy
  have H := smb_vl θ v h hh
  have r1 := sm_low (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n (ga v n s t h y) l)) (dfc θ) L (fun l hl => by
    show ratO.le (ratR.add ratR.one (ratR.neg (qm ratR (vl ratR n x l) (qc ratR (vl ratR n (ga v n s t h y) l))).w)) _
    have e : qm ratR (vl ratR n x l) (qc ratR (vl ratR n (ga v n s t h y) l)) =
        qm ratR (qm ratR (vl ratR n x l) (vl ratR v h (t l))) (qm ratR (qc ratR (vl ratR n y l)) (qc ratR (vl ratR v h (s l)))) := by
      rw [vl_ga v n s t h y l (hL l hl), qc_qm, qc_qm, TorusComb.qcc]
      repeat rw [qm_assoc]
    rw [e]
    exact word4 _ _ _ _ (ux x l) (uh _) (uq _ (ux y l)) (uq _ (uh _)) _ (X l) (H _) (Y l) (H _))
  have pz : ∀ z : Cf ratR n, smb θ n z = true → ratO.le (ratR.add (cN ratR P.length) (ratR.neg (ratR.mul (cN ratR P.length) (dfc θ)))) (up ratR P (vl ratR n z)) := fun z hz =>
    sm_low (pl ratR (vl ratR n z)) (dfc θ) P (fun p _ => by
      have Z := smb_vl θ n z hz
      have e : pl ratR (vl ratR n z) p = (qm ratR (qm ratR (vl ratR n z p.1) (vl ratR n z p.2.1)) (qm ratR (qc ratR (vl ratR n z p.2.2.1)) (qc ratR (vl ratR n z p.2.2.2)))).w := by
        unfold FlatStep.pl
        rw [qm_assoc ratR (qm ratR (vl ratR n z p.1) (vl ratR n z p.2.1))]
      rw [e]
      exact word4 _ _ _ _ (ux z _) (ux z _) (uq _ (ux z _)) (uq _ (ux z _)) _ (Z _) (Z _) (Z _) (Z _))
  have e2 : up ratR P (vl ratR n (ga v n s t h y)) = up ratR P (vl ratR n y) := sm_cgm _ _ P (fun p hp => by
    obtain ⟨l1, l2, l3, l4, c1, c2, c3, c4⟩ := hP p hp
    unfold FlatStep.pl
    rw [vl_ga v n s t h y _ l1, vl_ga v n s t h y _ l2, vl_ga v n s t h y _ l3, vl_ga v n s t h y _ l4, c1, c2, c3, c4]
    exact pe _ _ _ _ _ _ _ _ (uh _) (uh _) (uh _) (uh _))
  have p1 := pz x hx
  have p2 := pz y hy
  rw [← e2] at p2
  have m1 := ratO.mul_nonneg _ _ a0 (to_sub ratR ratO _ _ r1)
  have m2 := ratO.mul_nonneg _ _ b0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ p1) (to_sub ratR ratO _ _ p2))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ m1 m2) ?_
  show ratR.add (ratR.add (ratR.mul a (sm ratR (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n (ga v n s t h y) l)) L)) (ratR.mul b (ratR.add (up ratR P (vl ratR n x)) (up ratR P (vl ratR n (ga v n s t h y)))))) _ = _
  unfold Mx
  generalize sm ratR (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n (ga v n s t h y) l)) L = s1
  generalize up ratR P (vl ratR n x) = s2
  generalize up ratR P (vl ratR n (ga v n s t h y)) = s3
  generalize cN ratR L.length = z1
  generalize cN ratR P.length = z2
  generalize dfc θ = z3
  lib_ring

/-- the indicator of the near configurations -/
def un (m : Nat) (x : Cf ratR m) : Q := cond (smb θ m x) ratR.one ratR.zero

theorem un0 (m : Nat) (x : Cf ratR m) : ratO.le ratR.zero (un θ m x) := by
  unfold un
  cases smb θ m x with
  | true => exact one_nn
  | false => exact ratO.le_refl _
theorem un1 (m : Nat) (x : Cf ratR m) : ratO.le (un θ m x) ratR.one := by
  unfold un
  cases smb θ m x with
  | true => exact ratO.le_refl _
  | false => exact one_nn

variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (N : Nat)

/-- the weight of the near configurations -/
def mun (m : Nat) : Q := I ratR (wn w1 m) (ln l1 m) (un θ m)

include hL hP a0 b0 w0 in
/-- the kernel at near configurations -/
theorem wt_near (e0 : ratO.le (ratR.mul (Mx a b L P) (dfc θ)) (ratR.add (Mx a b L P) (Mx a b L P))) (x y : Cf ratR n) (hx : smb θ n x = true) (hy : smb θ n y = true) :
    ratO.le (ratR.mul (ExpGain.ex N (ratR.add (ratR.add (Mx a b L P) (Mx a b L P)) (ratR.neg (ratR.mul (Mx a b L P) (dfc θ))))) (mun θ w1 l1 v)) (Wt n v s t a b L P N w1 l1 x y) := by
  unfold mun
  rw [← I_c]
  refine I_mo ratR ratO _ _ (wn_nn w1 w0 v) _ _ (fun h => ?_)
  unfold un
  cases e : smb θ v h with
  | false =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ve_nn n a b L P a0 b0 N x (ga v n s t h y))
    show ratR.mul _ ratR.zero = ratR.zero
    lib_ring
  | true =>
    have q : Ve n a b L P N x (ga v n s t h y) = ExpGain.ex N (ratR.add (ax ratR a b L P n x (ga v n s t h y)) (Mx a b L P)) := po_cof _ _ _
    rw [q]
    show ratO.le (ratR.mul _ ratR.one) _
    rw [ratR.mul_comm, ratR.one_mul]
    refine ex_mo N _ _ (ratO.le_trans _ _ _ (to_sub ratR ratO _ _ e0) (R2aAbs.leq ratR ratO _ _ rfl)) ?_
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (ax_near n v s t a b L P hL hP a0 b0 θ x y h hx hy e)) ?_
    lib_ring

include hL hP a0 b0 w0 in
/-- **the quadratic form of the kernel at the indicator** -/
theorem form (e0 : ratO.le (ratR.mul (Mx a b L P) (dfc θ)) (ratR.add (Mx a b L P) (Mx a b L P))) :
    ratO.le (ratR.mul (ratR.mul (ExpGain.ex N (ratR.add (ratR.add (Mx a b L P) (Mx a b L P)) (ratR.neg (ratR.mul (Mx a b L P) (dfc θ))))) (mun θ w1 l1 v)) (ratR.mul (mun θ w1 l1 n) (mun θ w1 l1 n)))
      (FormPow.qf ratR (wn w1 n) (ln l1 n) (un θ n) (Wt n v s t a b L P N w1 l1)) := by
  have g := wt_near n v s t a b L P hL hP a0 b0 θ w1 l1 w0 N e0
  generalize ratR.mul (ExpGain.ex N (ratR.add (ratR.add (Mx a b L P) (Mx a b L P)) (ratR.neg (ratR.mul (Mx a b L P) (dfc θ))))) (mun θ w1 l1 v) = c at g ⊢
  have W0 : ∀ p q, ratO.le ratR.zero (Wt n v s t a b L P N w1 l1 p q) := fun p q => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 _ _ _)
  have r : ∀ x y, ratO.le (ratR.mul (un θ n x) (ratR.mul c (un θ n y))) (ratR.mul (un θ n x) (ratR.mul (Wt n v s t a b L P N w1 l1 x y) (un θ n y))) := fun x y => by
    unfold un
    cases e : smb θ n x with
    | false =>
      refine R2aAbs.leq ratR ratO _ _ ?_
      show ratR.mul ratR.zero _ = ratR.mul ratR.zero _
      lib_ring
    | true =>
      cases e' : smb θ n y with
      | false =>
        refine R2aAbs.leq ratR ratO _ _ ?_
        show ratR.mul ratR.one (ratR.mul _ ratR.zero) = ratR.mul ratR.one (ratR.mul _ ratR.zero)
        lib_ring
      | true =>
        refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ (g x y e e') (R2aAbs.leq ratR ratO _ _ ?_))
        · show ratR.mul ratR.one (ratR.mul c ratR.one) = c
          lib_ring
        · show _ = ratR.mul ratR.one (ratR.mul _ ratR.one)
          generalize Wt n v s t a b L P N w1 l1 x y = z
          lib_ring
  have s1 := I_mo ratR ratO (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) _ _ (fun x => I_mo ratR ratO (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) _ _ (r x))
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ s1 (R2aAbs.leq ratR ratO _ _ ?_))
  · have e : ∀ x, I ratR (wn w1 n) (ln l1 n) (fun y => ratR.mul (un θ n x) (ratR.mul c (un θ n y))) = ratR.mul (ratR.mul c (mun θ w1 l1 n)) (un θ n x) := fun x => by
      rw [I_c, I_c, ratR.mul_comm]
      rfl
    rw [I_cg ratR _ _ _ _ e, I_c]
    exact (ratR.mul_assoc _ _ _).symm
  · exact I_cg ratR _ _ _ _ (fun x => I_c ratR _ _ _ _)
end

/-! ## the weight of the near configurations -/

section
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (θ : Q)

theorem mun_s (n : Nat) : mun θ w1 l1 (n + 1) = ratR.mul (I ratR w1 l1 (fun g => cond (s1b θ g.1) ratR.one ratR.zero)) (mun θ w1 l1 n) := by
  have e : ∀ p : Cf ratR (n + 1), un θ (n + 1) p = ratR.mul (cond (s1b θ p.1.1) ratR.one ratR.zero) (un θ n p.2) := fun p => by
    show cond (cond (s1b θ p.1.1) (smb θ n p.2) false) ratR.one ratR.zero = _
    cases s1b θ p.1.1 with
    | true => exact (ratR.one_mul _).symm
    | false =>
      show ratR.zero = ratR.mul ratR.zero _
      lib_ring
  unfold mun
  refine (I_cg ratR _ _ _ _ e).trans ?_
  refine (I_pr ratR w1 l1 (wn w1 n) (ln l1 n) _).trans ?_
  exact I_fg ratR w1 l1 (wn w1 n) (ln l1 n) (fun g => cond (s1b θ g.1) ratR.one ratR.zero) (un θ n)

theorem mun_0 : mun θ w1 l1 0 = ratR.one := by
  show ratR.add (ratR.mul ratR.one ratR.one) ratR.zero = ratR.one
  lib_ring

variable (D : Nat) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one) (hx : ChiExp.Exa w1 l1 D) (M : Nat) (hM : M + 7 + 4 ≤ D)
  (q η : Q) (q0 : ratO.le ratR.zero q) (hq : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) q = cN ratR 16)
  (η0 : ratO.le ratR.zero η) (hη : ratO.le (ratR.mul (HaarChi.pw q (M + 7)) (pkM 0)) (ratR.mul η (pkM (M + 7))))
  (h2 : ratO.le (ratR.add (ratR.mul (Cw M) η) (ratR.mul (Cw M) η)) ratR.one)

include w0 w11 hx hM q0 hq η0 hη h2 in
/-- **one link** -/
theorem mass1 : ratO.le ratR.one (ratR.mul (ratR.add (Cw M) (Cw M)) (I ratR w1 l1 (fun g => cond (s1b θ g.1) ratR.one ratR.zero))) := by
  have p0 : ratO.le ratR.zero (pkM (M + 7)) := ratO.le_trans _ _ _ (be_nn (M + 7) (unG ratR).on) (be_pk (M + 7) _)
  have b : ∀ g : Un ratR, ratO.le (be (M + 7) g) (ratR.add (ratR.mul (pkM (M + 7)) (cond (s1b θ g.1) ratR.one ratR.zero)) (ratR.mul η (pkM (M + 7)))) := fun g => by
    have k := ratO.mul_nonneg _ _ η0 p0
    cases e : s1b θ g.1 with
    | true =>
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (be_pk (M + 7) g)) k) ?_
      show ratR.add (ratR.add (ratR.mul _ ratR.one) _) _ = _
      lib_ring
    | false =>
      have f := WeightMass.far q q0 g (FarWeight.tr_q q θ hq g e) 0 (M + 7)
      rw [Nat.zero_add] at f
      have f1 := ratO.mul_nonneg _ _ (FarWeight.pw_nn q q0 (M + 7)) (to_sub ratR ratO _ _ (be_pk 0 g))
      have f2 : ratO.le (be (M + 7) g) (ratR.mul η (pkM (M + 7))) := ratO.le_trans _ _ _ f (ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ f1 (by lib_ring)) hη)
      refine ratO.le_trans _ _ _ f2 (R2aAbs.leq ratR ratO _ _ ?_)
      show _ = ratR.add (ratR.mul _ ratR.zero) _
      lib_ring
  have i := I_mo ratR ratO w1 l1 w0 _ _ b
  have u : I ratR w1 l1 (fun _ => ratR.mul η (pkM (M + 7))) = ratR.mul η (pkM (M + 7)) := by
    refine (I_cg ratR w1 l1 _ (fun _ => ratR.mul (ratR.mul η (pkM (M + 7))) ratR.one) (fun _ => ?_)).trans ((I_c ratR w1 l1 _ (fun _ => ratR.one)).trans ?_)
    · exact ((ratR.mul_comm _ _).trans (ratR.one_mul _)).symm
    · have e : I ratR w1 l1 (fun _ => ratR.one) = ratR.one := (sm_cg ratR _ _ (fun x => by rw [ratR.mul_comm, ratR.one_mul]) l1).trans w11
      rw [e, ratR.mul_comm, ratR.one_mul]
  rw [I_ad, I_c, u] at i
  have r := BoxLoss.rat w1 l1 D hx M hM
  have pp := BoxLoss.mu_pos w1 l1 D w0 hx M hM
  have cp : ratO.le ratR.zero (Cw M) := SU2CharExp.cN_nn ratR ratO one_nn _
  have i' : ratO.le (mu1 w1 l1 M) (ratR.add (ratR.mul (pkM (M + 7)) (I ratR w1 l1 (fun g => cond (s1b θ g.1) ratR.one ratR.zero))) (ratR.mul η (pkM (M + 7)))) := i
  generalize I ratR w1 l1 (fun g => cond (s1b θ g.1) ratR.one ratR.zero) = μ at i' ⊢
  have ne : pkM (M + 7) ≠ ratR.zero := fun e => by
    rw [e] at i'
    refine pp.2 (ratO.le_antisymm _ _ (ratO.le_trans _ _ _ i' (R2aAbs.leq ratR ratO _ _ (by lib_ring))) pp.1)
  refine ratO.pos_cancel _ _ (pkM (M + 7)) p0 ne ?_
  have m1 := ratO.mul_nonneg _ _ cp (to_sub ratR ratO _ _ i')
  have m2 := ratO.mul_nonneg _ _ p0 (to_sub ratR ratO _ _ h2)
  have r' := to_sub ratR ratO _ _ r
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ r' r') (nn_add ratR ratO _ _ m1 m1)) m2) ?_
  generalize pkM (M + 7) = x
  generalize Cw M = y
  generalize mu1 w1 l1 M = z
  lib_ring

include w0 w11 hx hM q0 hq η0 hη h2 in
/-- **all links** -/
theorem mass : ∀ n, ratO.le ratR.one (ratR.mul (pk (ratR.add (Cw M) (Cw M)) n) (mun θ w1 l1 n))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      rw [mun_0]
      exact (ratR.one_mul _).symm)
  | n + 1 => by
    rw [mun_s]
    have a := mass1 w1 l1 θ D w0 w11 hx M hM q η q0 hq η0 hη h2
    have b := mass n
    have c := PlaqMove.mul_sq ratR ratO _ _ _ _ one_nn (ratO.le_trans _ _ _ one_nn b) a b
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm) (ratO.le_trans _ _ _ c (R2aAbs.leq ratR ratO _ _ ?_))
    show _ = ratR.mul (ratR.mul (ratR.add (Cw M) (Cw M)) (pk (ratR.add (Cw M) (Cw M)) n)) _
    generalize ratR.add (Cw M) (Cw M) = y
    generalize pk y n = z
    lib_ring
end

end TrFloor

#print axioms TrFloor.word4
#print axioms TrFloor.ax_near
#print axioms TrFloor.form
#print axioms TrFloor.mass
