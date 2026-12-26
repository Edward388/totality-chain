/-
  ym/AllBox — T45, CL3, boxes with general sides, step 13c: one limit for all boxes with sides 4 N of comparable size.
    grow, all3   the losses when the three space sides are changed from A to arbitrary values between A and 2 A + 1
    step_m       the change of the means when one side is changed from sd T to sd T', T, T' ≥ 2 r + 1, from the loss at the side hd r
    near         from the cube with sides sd A, A = dd r, to every box with sides sd T0, ..., sd T3, A ≤ Ti ≤ 2 A + 1
    shell        every N ≥ A lies between dn A j and 2 (dn A j) + 1 for some j, so every cube with side 4 (N + 1) is covered
    lim_all      **after a closed box: for every cube of side 2^c and δ > 0 there is J such that the means of every product of plaquettes in
                 the cube, in any two boxes with sides sd Ti and sd Ti' of the shells number ≥ J, differ by at most δ at all large
                 orders of truncation**
    lim_small    for small β there is no further hypothesis
  sd T = 4 (T + 1), so the sides are arbitrary multiples of 4, the ratio of two sides of one box being at most 2; the restriction to powers
  of two in ym/ObsVal is removed for these shapes.  That some box closes is a hypothesis (OneCell, open).  Lean 4 core only, no axioms.
-/
import ym.MeanMid
import ym.ObsClu

namespace AllBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct TrBox LimLe GSeq BoxIter
open TwistBox (St sg)
open RadMom (ab ab_add)
open YMChain (Pos)
open BoxDbl (b2 b2_nn An)
open ClosedStep (cm sq le_cg sd hd sd_big F0 bb)
open SideLim (dd)
open FluxSwap (PF s0 s0_ab pn_0)
open ClosedCyc (l le_dec Start)
open ExpLoss (Lz o1 lnn o1_nn ep ep_nn ep_le exp_loss ex_a ex_b lstep lweak n1 n2)
open PairBox (t1 t2)
open ObsSwap (Oz OkM qo tO ok_tO k_o)
open ObsCube (MO moA moB mo_tr mo_mono sm_ok sm_sd mj_le dd_le ms obs_lim)
open WedgeConv (Mj)
open MeanStep (Me me_mono pf_ge)
open MeanLim (dn_mj me_cg bn)
open InfMean (me_q index_of)
open ObsVal (mo ep_an)
open ObsClu (Ev ep5 E5)
open SideMid (lmid fc)

/-! ## the losses -/

/-- the constants of one change of a side -/
theorem fc_num (x : Q) (hx : ratO.le ratR.zero x) (h1 : ratO.le x (l 100)) :
    ratO.le (fc (ratR.mul (l 10000) x) (ratR.mul (l 5001) (ratR.mul x x))) (o1 (ratR.mul (l 31000) x)) := by
  have X0 := ratO.mul_nonneg _ _ (lnn 10000) hx
  have y1 : ratO.le (ratR.mul (l 5001) (ratR.mul x x)) (ratR.mul (l 51) x) := by
    have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (lnn 5001) hx) (UVRec.to_sub ratR ratO _ _ h1)
    have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.mul (.l 5001) (.l 100)) (.l 51) (by decide +kernel))) hx
    change ratO.le _ (ratR.mul (ratR.add (l 51) (ratR.neg (ratR.mul (l 5001) (l 100)))) x) at b
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize l 5001 = u
    generalize l 100 = v
    generalize l 51 = w
    lib_ring
  have k1 := n2 (l 10000) (l 10000) (l 30400) (l 100) x _ (lnn _) (lnn _) hx h1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 10000) (.l 10000)) (.mul (.mul (.l 10000) (.l 10000)) (.l 100))) (.mul (.l 10000) (.mul (.add .o (.mul (.l 10000) (.l 100))) (.add .o (.mul (.l 10000) (.l 100)))))) (.l 30400) (by decide +kernel))
  have k2 := n2 (l 51) (l 30400) (l 31000) (l 100) x _ (lnn _) (lnn _) hx h1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 51) (.l 51)) (.mul (.mul (.l 51) (.l 51)) (.l 100))) (.mul (.l 30400) (.mul (.add .o (.mul (.l 51) (.l 100))) (.add .o (.mul (.l 51) (.l 100)))))) (.l 31000) (by decide +kernel))
  have py := ratO.mul_nonneg _ _ (lnn 5001) (SphPos.sq0 x)
  have a0 := o1_nn _ py
  have b0 := o1_nn _ (ratO.mul_nonneg _ _ (lnn 51) hx)
  have oy : ratO.le (o1 (ratR.mul (l 5001) (ratR.mul x x))) (o1 (ratR.mul (l 51) x)) := ratO.add_le_add _ _ _ _ (ratO.le_refl _) y1
  have s : ratO.le (ratR.mul (o1 (ratR.mul (l 5001) (ratR.mul x x))) (o1 (ratR.mul (l 5001) (ratR.mul x x)))) (ratR.mul (o1 (ratR.mul (l 51) x)) (o1 (ratR.mul (l 51) x))) :=
    ratO.le_trans _ _ _ (GramCorr.mr _ _ _ oy a0) (LimLe.le_mulr _ _ _ b0 oy)
  have c0 : ratO.le ratR.zero (ratR.mul (o1 (ratR.mul (l 10000) x)) (ratR.mul (o1 (ratR.mul (l 10000) x)) (o1 (ratR.mul (l 10000) x)))) :=
    ratO.mul_nonneg _ _ (o1_nn _ X0) (SphPos.sq0 _)
  refine ratO.le_trans _ _ _ (GramCorr.mr _ _ _ s c0) (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (SphPos.sq0 _) ?_) k2)
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) k1
  generalize o1 (ratR.mul (l 10000) x) = z
  lib_ring

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

/-- **the side 3 from t to t + i, i ≤ t + 1** -/
theorem grow (a b d t i : Nat) (x : Q) (hx : ratO.le ratR.zero x) (h1 : ratO.le x (l 100)) (hi : i ≤ t + 1) (h : Lz g (a, b, d, t) x x x x) :
    Lz g (a, b, d, t + i) (ratR.mul (l 31000) x) (ratR.mul (l 31000) x) (ratR.mul (l 31000) x) (ratR.mul (l 31000) x) := by
  have X0 := ratO.mul_nonneg _ _ (lnn 10000) hx
  have q0 := SphPos.sq0 x
  have py := ratO.mul_nonneg _ _ (lnn 5001) q0
  have w : ratO.le x (ratR.mul (l 10000) x) := ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul x).symm) (FreeIter.mr _ _ _ (le_dec .o (.l 10000) (by decide +kernel)) hx)
  have h' := lweak g hg _ _ _ _ _ _ h w w w w
  have q1 : ratO.le (ratR.mul x x) (l 1) := ratO.le_trans _ _ _ (FreeIter.q2_le _ _ hx h1) (le_dec (.mul (.l 100) (.l 100)) (.l 1) (by decide +kernel))
  have g1 := n1 (l 10000) (l 5001) (l 1) x (lnn _) q1 (le_dec (.add (.mul (.l 10000) (.l 10000)) (.mul (.mul (.l 5001) (.mul (.l 10000) (.l 10000))) (.l 1))) (.add (.l 5001) (.l 5001)) (by decide +kernel))
  have big : ∀ P : Q, ratO.le P (o1 P) := fun P => by
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ one_nn (R2aAbs.leq ratR ratO _ _ ?_)
    unfold o1
    lib_ring
  have L := (lstep g hg a b d t _ _ _ _ _ _ _ _ h' X0 X0 X0 py g1 (big _) (big _) (big _)).l3
  have f := fc_num x hx h1
  have m := lmid g hg a b d t _ _ _ _ _ _ _ _ h' L X0 X0 X0 X0 py f f f i hi
  have w3 : ratO.le (ratR.mul (l 10000) x) (ratR.mul (l 31000) x) := FreeIter.mr _ _ _ (le_dec (.l 10000) (.l 31000) (by decide +kernel)) hx
  exact lweak g hg _ _ _ _ _ _ m (ratO.le_refl _) (ratO.le_refl _) (ratO.le_refl _) w3

/-- 3.1³ x -/
abbrev x3 (x : Q) : Q := ratR.mul (l 31000) (ratR.mul (l 31000) (ratR.mul (l 31000) x))

/-- **the three space sides** -/
theorem all3 (A r : Nat) (x : Q) (hx : ratO.le ratR.zero x) (h1 : ratO.le x (l 10)) (h : Lz g (A, A, A, r) x x x x) (i0 i1 i2 : Nat) (e0 : i0 ≤ A + 1) (e1 : i1 ≤ A + 1) (e2 : i2 ≤ A + 1) :
    Lz g (A + i0, A + i1, A + i2, r) (x3 x) (x3 x) (x3 x) (x3 x) := by
  have p1 := ratO.mul_nonneg _ _ (lnn 31000) hx
  have p2 := ratO.mul_nonneg _ _ (lnn 31000) p1
  have u0 : ratO.le x (l 100) := ratO.le_trans _ _ _ h1 (le_dec (.l 10) (.l 100) (by decide +kernel))
  have u1 : ratO.le (ratR.mul (l 31000) x) (l 100) := ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn _) h1) (le_dec (.mul (.l 31000) (.l 10)) (.l 100) (by decide +kernel))
  have u2 : ratO.le (ratR.mul (l 31000) (ratR.mul (l 31000) x)) (l 100) :=
    ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn _) (LimLe.le_mulr _ _ _ (lnn _) h1)) (le_dec (.mul (.l 31000) (.mul (.l 31000) (.l 10))) (.l 100) (by decide +kernel))
  have s2 := ex_a g _ _ _ _ _ (grow g hg A A r A i2 x hx u0 e2 (ex_a g _ _ _ _ _ h))
  have s1 := ex_b g _ _ _ _ _ (grow g hg (A + i2) r A A i1 _ p1 u1 e1 (ex_b g _ _ _ _ _ s2))
  exact ex_b g _ _ _ _ _ (ex_a g _ _ _ _ _ (grow g hg r (A + i2) (A + i1) A i0 _ p2 u2 e0 (ex_a g _ _ _ _ _ (ex_b g _ _ _ _ _ s1))))

/-! ## the means -/

/-- **one side changed** -/
theorem step_m (a b d r u u' m v : Nat) (hm : m + v = 4 * r + 2) (ha : m ≤ a) (hb : m ≤ b) (hd' : m ≤ d) (x : Q) (hx : ratO.le ratR.zero x) (h : Lz g (a, b, d, r) x x x x) :
    MO g m (sd a, sd b, sd d, sd (dd r + u)) (sd a, sd b, sd d, sd (dd r + u')) (ratR.add (ratR.mul x (ratR.add ratR.one x)) (ratR.mul x (ratR.add ratR.one x))) := fun w hw => by
  have hL : 1 < sd a ∧ 1 < sd b ∧ 1 < sd d := ⟨sd_big a, sd_big b, sd_big d⟩
  have pn : ∀ n q, An (sd a, sd b, sd d) g s0 n q = PF (sd a, sd b, sd d, n + 1) F0 (b2 g) q := fun n q => pn_0 q (sd a, sd b, sd d) n g
  have lz : Le (sq (An (sd a, sd b, sd d) g s0 (t1 r))) (cm (ratR.add ratR.one x) (An (sd a, sd b, sd d) g s0 (t2 r))) :=
    le_cg _ _ _ _ (fun q => congrArg (fun y => ratR.mul y y) (pn (t1 r) q).symm) (fun q => congrArg (ratR.mul (o1 x)) (pn (t2 r) q).symm) h.l3
  have ow := ok_tO (sd a, sd b, sd d) m (ms m a ha) (ms m b hb) (ms m d hd') w hw
  have hn : ∀ u, t1 (dd (dd r + u)) = m + (r + r + 1) + 1 + (v + 4 * u + (r + r + 1) + 1) + 1 := fun u => by
    rw [show m + (r + r + 1) + 1 + (v + 4 * u + (r + r + 1) + 1) + 1 = m + v + 4 * u + (4 * r + 5) by lib_nat, hm]
    show r + r + 1 + u + (r + r + 1 + u) + 1 + (r + r + 1 + u + (r + r + 1 + u) + 1) + 1 = _
    lib_nat
  have e1 : ∀ c, r + (c + m + r + 3) = c + (r + r + 1) + 1 + m + 1 := fun c => by lib_nat
  have e2 : ∀ c, r + (c + m + r + 3) = m + (r + r + 1 + c + 1) + 1 := fun c => by lib_nat
  have q := MeanMid.mean_two (sd a, sd b, sd d) g s0 hg s0_ab hL (tO w) m r r (v + 4 * u) (v + 4 * u') (dd (dd r + u)) (dd (dd r + u')) ow (hn u) (hn u') _ _ _ _ (e1 _) (e1 _) (e2 _) (e2 _) x x hx hx lz lz
  have mt : ∀ u, m < sd (dd r + u) := fun u => by
    have k : sd (dd r + u) = m + v + 4 * u + (4 * r + 6) := by
      rw [hm]
      show r + r + 1 + u + (r + r + 1 + u) + 1 + (r + r + 1 + u + (r + r + 1 + u) + 1) + 1 + 1 = _
      lib_nat
    rw [k, show m + v + 4 * u + (4 * r + 6) = m + 1 + (v + 4 * u + (4 * r + 5)) by lib_nat]
    exact Nat.le_add_right _ _
  have os : ∀ u, ObsSwap.OkS (sd a, sd b, sd d, sd (dd r + u)) w := fun u => sm_ok m _ ⟨ms m a ha, ms m b hb, ms m d hd', mt u⟩ w hw
  have kq : ∀ u s, ObsBox.oq (sd a, sd b, sd d) g s0 (t1 (dd (dd r + u))) (tO w) s = qo (sd a, sd b, sd d, sd (dd r + u)) (sg F0) (b2 g) w s := fun u => k_o g (sd a, sd b, sd d) (t1 (dd (dd r + u))) w (os u)
  exact me_cg (fun s => (kq u s).symm) (fun s => (pn _ s).symm) (fun s => (kq u' s).symm) (fun s => (pn _ s).symm) q

omit hg in
/-- the constant -/
theorem c4 (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 1)) :
    let z := x3 (ratR.mul (l 84450) e)
    let y := ratR.add (ratR.mul z (ratR.add ratR.one z)) (ratR.mul z (ratR.add ratR.one z))
    ratO.le (ratR.add (ratR.add (ratR.add y y) y) y) (ratR.mul (l 22000000) e) := by
  intro z y
  have k0 : ratO.le ratR.zero (ratR.mul (l 31000) (ratR.mul (l 31000) (ratR.mul (l 31000) (l 84450)))) :=
    ratO.mul_nonneg _ _ (lnn _) (ratO.mul_nonneg _ _ (lnn _) (ratO.mul_nonneg _ _ (lnn _) (lnn _)))
  have N := UVRec.to_sub ratR ratO _ _ (le_dec (.mul (.mul (.add (.add .o .o) (.add .o .o)) (.add .o .o)) (.mul (.mul (.l 31000) (.mul (.l 31000) (.mul (.l 31000) (.l 84450)))) (.add .o (.mul (.mul (.l 31000) (.mul (.l 31000) (.mul (.l 31000) (.l 84450)))) (.l 1)))))
    (.l 22000000) (by decide +kernel))
  change ratO.le _ (ratR.add (l 22000000) (ratR.neg (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add ratR.one ratR.one))
    (ratR.mul (ratR.mul (l 31000) (ratR.mul (l 31000) (ratR.mul (l 31000) (l 84450)))) (ratR.add ratR.one (ratR.mul (ratR.mul (l 31000) (ratR.mul (l 31000) (ratR.mul (l 31000) (l 84450)))) (l 1))))))) at N
  have ez : z = ratR.mul (ratR.mul (l 31000) (ratR.mul (l 31000) (ratR.mul (l 31000) (l 84450)))) e := by
    show x3 (ratR.mul (l 84450) e) = _
    unfold x3
    generalize l 31000 = u
    generalize l 84450 = v
    lib_ring
  have two : ratO.le ratR.zero (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add ratR.one ratR.one)) :=
    ratO.mul_nonneg _ _ (LimLe.add_nn _ _ LimLe.two_pos.1 LimLe.two_pos.1) LimLe.two_pos.1
  have a := ratO.mul_nonneg _ _ N he
  have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ two (ratO.mul_nonneg _ _ he (SphPos.sq0 (ratR.mul (l 31000) (ratR.mul (l 31000) (ratR.mul (l 31000) (l 84450))))))) (UVRec.to_sub ratR ratO _ _ h1)
  show ratO.le (ratR.add (ratR.add (ratR.add (ratR.add (ratR.mul z _) (ratR.mul z _)) (ratR.add (ratR.mul z _) (ratR.mul z _))) (ratR.add (ratR.mul z _) (ratR.mul z _))) (ratR.add (ratR.mul z _) (ratR.mul z _))) _
  rw [ez]
  generalize ratR.mul (l 31000) (ratR.mul (l 31000) (ratR.mul (l 31000) (l 84450))) = k at *
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize l 22000000 = u
  generalize l 1 = v
  lib_ring

/-- the loss at a quarter of the period -/
theorem quart_u (r : Nat) (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 100)) (h : Lz g (r, r, r, r) e e e e) :
    Lz g (dd r, dd r, dd r, r) (ratR.mul (l 84450) e) (ratR.mul (l 84450) e) (ratR.mul (l 84450) e) (ratR.mul (l 84450) e) :=
  lweak g hg _ _ _ _ _ _ (CorrDec.quart g hg r r r r e he h1 h) (ObsClu.sq_lin 124510 _ he h1 (by decide +kernel)) (ObsClu.sq_lin 144550 _ he h1 (by decide +kernel))
    (ObsClu.sq_lin 83840 _ he h1 (by decide +kernel)) (ratO.le_refl _)

/-- **from the cube to the boxes of the shell** -/
theorem near (r m v : Nat) (hm : m + v = 4 * r + 2) (hA : m ≤ dd r) (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 1)) (h : Lz g (r, r, r, r) e e e e) (i0 i1 i2 i3 : Nat)
    (e1 : i1 ≤ dd r + 1) (e2 : i2 ≤ dd r + 1) (e3 : i3 ≤ dd r + 1) :
    MO g m (sd (dd r), sd (dd r), sd (dd r), sd (dd r)) (sd (dd r + i0), sd (dd r + i1), sd (dd r + i2), sd (dd r + i3)) (ratR.mul (l 22000000) e) := by
  have u1 : ratO.le e (l 100) := ratO.le_trans _ _ _ h1 (le_dec (.l 1) (.l 100) (by decide +kernel))
  have q := quart_u g hg r e he u1 h
  have x0 := ratO.mul_nonneg _ _ (lnn 84450) he
  have x1 : ratO.le (ratR.mul (l 84450) e) (l 10) := ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn _) h1) (le_dec (.mul (.l 84450) (.l 1)) (.l 10) (by decide +kernel))
  have z0 : ratO.le ratR.zero (x3 (ratR.mul (l 84450) e)) := ratO.mul_nonneg _ _ (lnn _) (ratO.mul_nonneg _ _ (lnn _) (ratO.mul_nonneg _ _ (lnn _) x0))
  have o : 0 ≤ dd r + 1 := Nat.zero_le _
  have L := all3 g hg (dd r) r _ x0 x1 q
  have M : ∀ i, m ≤ dd r + i := fun i => Nat.le_trans hA (Nat.le_add_right _ _)
  have S := fun a0 a1 a2 (h0 : a0 ≤ dd r + 1) (h1 : a1 ≤ dd r + 1) (h2 : a2 ≤ dd r + 1) u =>
    step_m g hg (dd r + a0) (dd r + a1) (dd r + a2) r 0 u m v hm (M a0) (M a1) (M a2) _ z0 (L a0 a1 a2 h0 h1 h2)
  have m0 := M 0
  have n0 := M i0
  have n1 := M i1
  have n2 := M i2
  have n3 := M i3
  have s3 := S 0 0 0 o o o i3
  have s2 := moA g _ m (dd r + 0) (dd r + 0) (dd r + 0) (dd r + i3) (dd r + 0) (dd r + 0) (dd r + i2) (dd r + i3) (S 0 0 i3 o o e3 i2)
  have s1 := moB g _ m (dd r + 0) (dd r + 0) (dd r + i2) (dd r + i3) (dd r + 0) (dd r + i1) (dd r + i2) (dd r + i3) (S i2 i3 0 e2 e3 o i1)
  have s0' := moA g _ m (dd r + 0) (dd r + i1) (dd r + i2) (dd r + i3) (dd r + i0) (dd r + i1) (dd r + i2) (dd r + i3)
    (moB g _ m (dd r + i1) (dd r + 0) (dd r + i3) (dd r + i2) (dd r + i1) (dd r + i0) (dd r + i3) (dd r + i2) (S i3 i2 i1 e3 e2 e1 i0))
  have t2' := mo_tr g hg m _ _ _ _ _ _ _ _ _ _ _ _ _ _ s3 s2
  have t1' := mo_tr g hg m _ _ _ _ _ _ _ _ _ _ _ _ _ _ t2' s1
  have t0' := mo_tr g hg m _ _ _ _ _ _ _ _ _ _ _ _ _ _ t1' s0'
  exact mo_mono g hg m _ _ _ _ _ _ _ _ _ _ (c4 e he h1) t0'

end

/-! ## all boxes -/

/-- **every N ≥ A is in a shell** -/
theorem shell (A : Nat) : ∀ u, ∃ j i s, A + u = ClosedCyc.dn A j + i ∧ i + s = ClosedCyc.dn A j + 1
  | 0 => ⟨0, 0, A + 1, rfl, Nat.zero_add _⟩
  | u + 1 => by
    obtain ⟨j, i, s, h, k⟩ := shell A u
    cases s with
    | succ s => exact ⟨j, i + 1, s, congrArg (· + 1) h, (show i + 1 + s = i + (s + 1) by lib_nat).trans k⟩
    | zero =>
      refine ⟨j + 1, 1, dd (ClosedCyc.dn A j), ?_, Nat.add_comm _ _⟩
      have k' : i = ClosedCyc.dn A j + 1 := k
      show A + u + 1 = dd (ClosedCyc.dn A j) + 1
      rw [h, k']
      rfl

/-- the box with the sides sd (A + i) -/
abbrev bi (A : Nat) (i : Nat × Nat × Nat × Nat) : St := (sd (A + i.1), sd (A + i.2.1), sd (A + i.2.2.1), sd (A + i.2.2.2))
/-- all sides are at most sd (2 A + 1) -/
abbrev Sh (A : Nat) (i : Nat × Nat × Nat × Nat) : Prop := i.1 ≤ A + 1 ∧ i.2.1 ≤ A + 1 ∧ i.2.2.1 ≤ A + 1 ∧ i.2.2.2 ≤ A + 1

theorem ep5_1 (j : Nat) : ratO.le (ep (j + 5)) (l 1) := ratO.le_trans _ _ _ (ep5 j) (le_dec E5 (.l 1) (by decide +kernel))

section
variable (g : Q) (hg : ratO.le ratR.zero g) (n r : Nat) (hr : r = Mj n) (h : Start g (r, r, r, r))
include hg hr h

theorem near_c (c j : Nat) (i : Nat × Nat × Nat × Nat) (hi : Sh (ClosedCyc.dn r (c + j + 6)) i) :
    MO g (Mj c) (bn r (c + j + 6)) (bi (ClosedCyc.dn r (c + j + 6)) i) (ratR.mul (l 22000000) (ep (c + j + 5))) := by
  have hR : ClosedCyc.dn r (c + j + 5) = Mj (c + (n + j + 5)) := by
    rw [hr, dn_mj]
    exact congrArg Mj (show n + (c + j + 5) = c + (n + j + 5) by lib_nat)
  have m1 : Mj c ≤ ClosedCyc.dn r (c + j + 5) := by
    rw [hR]
    exact mj_le c _
  obtain ⟨z, hz⟩ := LibNatSub.le_ex m1
  have hm : Mj c + (z + 3 * ClosedCyc.dn r (c + j + 5) + 2) = 4 * ClosedCyc.dn r (c + j + 5) + 2 := by
    rw [show Mj c + (z + 3 * ClosedCyc.dn r (c + j + 5) + 2) = (Mj c + z) + 3 * ClosedCyc.dn r (c + j + 5) + 2 by lib_nat, ← hz]
    lib_nat
  exact near g hg (ClosedCyc.dn r (c + j + 5)) (Mj c) _ hm (dd_le _ _ m1) (ep (c + j + 5)) (ep_nn _) (ep5_1 _) (exp_loss g hg r h (c + j + 5)) i.1 i.2.1 i.2.2.1 i.2.2.2 hi.2.1 hi.2.2.1 hi.2.2.2

omit hr h in
/-- the errors add -/
theorem join (m A B x0 x1 x2 x3 z0 z1 z2 z3 : Nat) (e f e' : Q) (hA : m ≤ A) (hB : m ≤ B) (h0 : m ≤ x0) (h1 : m ≤ x1) (h2 : m ≤ x2) (h3 : m ≤ x3) (k0 : m ≤ z0) (k1 : m ≤ z1) (k2 : m ≤ z2) (k3 : m ≤ z3)
    (a : MO g m (sd A, sd A, sd A, sd A) (sd x0, sd x1, sd x2, sd x3) e) (d : MO g m (sd A, sd A, sd A, sd A) (sd B, sd B, sd B, sd B) f) (b : MO g m (sd B, sd B, sd B, sd B) (sd z0, sd z1, sd z2, sd z3) e') :
    MO g m (sd x0, sd x1, sd x2, sd x3) (sd z0, sd z1, sd z2, sd z3) (ratR.add (ratR.add e f) e') := by
  have a' : MO g m (sd x0, sd x1, sd x2, sd x3) (sd A, sd A, sd A, sd A) e := fun w hw => ShapeLim.me_sy (a w hw)
  have t := mo_tr g hg m x0 x1 x2 x3 A A A A B B B B e f a' d
  exact mo_tr g hg m x0 x1 x2 x3 B B B B z0 z1 z2 z3 (ratR.add e f) e' t b

/-- the constant of two shells -/
abbrev Cs : Q := ratR.add (ratR.add (l 22000000) (l 1070000)) (l 22000000)

/-- **two boxes in two shells** -/
theorem two (c j k : Nat) (i i' : Nat × Nat × Nat × Nat) (hi : Sh (ClosedCyc.dn r (c + j + 6)) i) (hi' : Sh (ClosedCyc.dn r (c + (j + k) + 6)) i') :
    MO g (Mj c) (bi (ClosedCyc.dn r (c + j + 6)) i) (bi (ClosedCyc.dn r (c + (j + k) + 6)) i') (ratR.mul Cs (ep (c + j + 5))) := by
  have a := near_c g hg n r hr h c j i hi
  have b := near_c g hg n r hr h c (j + k) i' hi'
  have d := obs_lim g hg c n r hr h k (c + j + 6) (n + j + 4) (by lib_nat)
  rw [show c + j + 6 + k = c + (j + k) + 6 by lib_nat] at d
  have mA : ∀ q, Mj c ≤ ClosedCyc.dn r (c + q + 6) := fun q => by
    rw [hr, dn_mj, show n + (c + q + 6) = c + (n + q + 6) by lib_nat]
    exact mj_le c _
  have M : ∀ q u, Mj c ≤ ClosedCyc.dn r (c + q + 6) + u := fun q u => Nat.le_trans (mA q) (Nat.le_add_right _ _)
  have t := join g hg (Mj c) (ClosedCyc.dn r (c + j + 6)) (ClosedCyc.dn r (c + (j + k) + 6)) _ _ _ _ _ _ _ _ _ _ _ (mA j) (mA (j + k)) (M j i.1) (M j i.2.1) (M j i.2.2.1) (M j i.2.2.2)
    (M (j + k) i'.1) (M (j + k) i'.2.1) (M (j + k) i'.2.2.1) (M (j + k) i'.2.2.2) a d b
  refine mo_mono g hg (Mj c) _ _ _ _ _ _ _ _ _ _ ?_ t
  have s1 : ratO.le (ep (c + j + 6)) (ep (c + j + 5)) := ep_an (c + j + 5) 1
  have s2 : ratO.le (ep (c + (j + k) + 5)) (ep (c + j + 5)) := by
    rw [show c + (j + k) + 5 = c + j + 5 + k by lib_nat]
    exact ep_an (c + j + 5) k
  have u1 := LimLe.le_mulr _ _ _ (lnn 1070000) s1
  have u2 := LimLe.le_mulr _ _ _ (lnn 22000000) s2
  refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ (ratO.add_le_add _ _ _ _ (ratO.le_refl _) u1) u2) (R2aAbs.leq ratR ratO _ _ ?_)
  unfold Cs
  generalize l 22000000 = p
  generalize l 1070000 = q
  lib_ring

/-- **one limit for all boxes** -/
theorem lim_all (c : Nat) (δ : Q) (hδ : Pos ratR ratO δ) : ∃ J, ∀ j k i i', Sh (ClosedCyc.dn r (c + (J + j) + 6)) i → Sh (ClosedCyc.dn r (c + (J + j + k) + 6)) i' → ∀ w, OkM (Mj c) w →
    Ev (fun q => ab ratR ratO (ratR.add (mo g (bi (ClosedCyc.dn r (c + (J + j) + 6)) i) w q) (ratR.neg (mo g (bi (ClosedCyc.dn r (c + (J + j + k) + 6)) i') w q))) δ) := by
  obtain ⟨e, he, e2⟩ := half δ hδ
  have C0 : ratO.le ratR.zero Cs := LimLe.add_nn _ _ (LimLe.add_nn _ _ (lnn _) (lnn _)) (lnn _)
  obtain ⟨J, hJ⟩ := index_of Cs e C0 he
  refine ⟨J, fun j k i i' hi hi' w hw => ?_⟩
  obtain ⟨m, hm⟩ := me_q _ _ _ _ _ (pf_ge g hg _ _ _ _) (pf_ge g hg _ _ _ _) (two g hg n r hr h c (J + j) k i i' hi hi' w hw) e he
  refine ⟨m, fun q => RadMom.ab_le ratR ratO _ _ _ (hm q) ?_⟩
  have x := ep_an (J + 3) (c + j + 2)
  rw [show J + 3 + (c + j + 2) = c + (J + j) + 5 by lib_nat] at x
  rw [← e2]
  exact ratO.add_le_add _ _ _ _ (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ C0 x) hJ) (ratO.le_refl _)

end

/-- **small β, no further hypothesis** -/
theorem lim_small : ∃ G0, Pos ratR ratO G0 ∧ ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 → ∃ r, ∀ c δ, Pos ratR ratO δ → ∃ J, ∀ j k i i',
    Sh (ClosedCyc.dn r (c + (J + j) + 6)) i → Sh (ClosedCyc.dn r (c + (J + j + k) + 6)) i' → ∀ w, OkM (Mj c) w →
    Ev (fun q => ab ratR ratO (ratR.add (mo g (bi (ClosedCyc.dn r (c + (J + j) + 6)) i) w q) (ratR.neg (mo g (bi (ClosedCyc.dn r (c + (J + j + k) + 6)) i') w q))) δ) := by
  obtain ⟨G0, p0, k, h⟩ := RateLoc.one_small'
  refine ⟨G0, p0, fun g hg hl => ?_⟩
  obtain ⟨n0, e0, o⟩ := BandReach.one_of_ls g k (h g hg hl)
  have s := FallIff.one_sym g hg n0 o
  have e5 := ClosedCyc.sd_pow n0 (k + 2) e0 5
  exact ⟨_, fun c δ hδ => lim_all g hg (k + 5) _ (MeanLim.sd_inj _ _ (e5.trans (MeanLim.mj_pow (k + 5)).symm)) s c δ hδ⟩

end AllBox

#print axioms AllBox.grow
#print axioms AllBox.all3
#print axioms AllBox.near
#print axioms AllBox.shell
#print axioms AllBox.lim_all
#print axioms AllBox.lim_small
