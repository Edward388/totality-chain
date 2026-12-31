/-
  ym/BandFin — T45, CL1-b3 (Band0, region of BandP, step 47m-15fs): **the loss is at most a power of the coupling where β is at least a power of the side**.
    lams     the coupling as (W^7) / R² with R rational, up to an error 1 / P
    big      β ≥ (2^k)^11522 is above the scale of ym/WPick
    fin      **∃ C s, BandP C s 11522 3**: for k ≥ 3 and (2^k)^11522 ≤ 1 + β the loss Z(T/2, L, L, L)² / Z(T, L, L, L), T = L = 2^(k+2), is at most C (1 + β)^s
  C and s do not depend on the box or on the coupling.  Below that region (large boxes at a fixed coupling) nothing is said: Band0, OneCell and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatLoss
import ym.NearLam
import ym.CntNum
import ym.BandPoly

namespace BandFin

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open TreeAll AxOne
open SU2Char (cN)
open LinkIntegral (pwR)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)
open PeakSum (cn)
open OneRat (cm)
open MonNum (m m_mul nn mono)
open YMChain (Pos)
open ActLow (lam)
open BoxLow (nP q4)
open GSeq (zn)
open NumSys (nj)
open BoxDbl (b2 b2_nn)
open BandPoly (BandP)
open ClosedStep (F0)
open CstPow (Dt Hd mu Ct)
open BoxTwo (Ka)
open BoxAny (Kd)

theorem ps {x : Q} (h : ratO.le ratR.one x) : Pos ratR ratO x := HomPos.pos_ge _ h

theorem lz (x : Q) (h : ratO.le ratR.one x) : ratO.le ratR.zero x := ratO.le_trans _ _ _ o1 h

/-- **the coupling as a natural number over a square** -/
theorem lams (x P : Q) (V : Nat) (V1 : 1 ≤ V) (hx : ratO.le ratR.one x) (hP : ratO.le ratR.one P) :
    ∃ (M p1 q1 : Nat) (io R : Q), M + 1 = V ∧ 1 ≤ p1 ∧ 1 ≤ q1 ∧ ratO.le ratR.zero io ∧ ratO.le ratR.zero R ∧ ratR.mul io (ratR.mul R R) = ratR.one ∧ ratR.mul (cN ratR q1) R = cN ratR p1 ∧
      ratO.le (lam io M) x ∧ ratO.le (ratR.mul (ratR.add x (ratR.neg (lam io M))) P) ratR.one := by
  cases V with
  | zero => exact absurd V1 (Nat.not_succ_le_zero 0)
  | succ M =>
    have c1 := RatPick.one_c V1
    have c0 := cn (M + 1)
    have vp : ratO.le ratR.one (ratR.mul (cN ratR (M + 1)) P) := by
      have a := mm _ _ _ _ o1 (lz P hP) c1 hP
      rw [ratR.one_mul] at a
      exact a
    obtain ⟨hj, j0⟩ := RatPick.inv (M + 1) V1
    have hη := mul_invQ _ (ps vp).2
    have η0 := LinkSum.inv_nn _ _ hη (ps vp).1
    generalize invQ (cN ratR (M + 1)) = j at hj j0
    generalize invQ (ratR.mul (cN ratR (M + 1)) P) = η at hη η0
    have pη : Pos ratR ratO η := LatShift.pos_r _ _ (lz _ vp) (R2aAbs.leq ratR ratO _ _ hη.symm)
    have pj : Pos ratR ratO j := LatShift.pos_r _ _ c0 (R2aAbs.leq ratR ratO _ _ hj.symm)
    obtain ⟨N, a, s, N1, a1, s0, e, h1, h2⟩ := LamPick.near (ratR.mul x j) η (LatPow.pp_mul _ _ (ps hx) pj) pη
    obtain ⟨hi, i0⟩ := RatPick.inv a a1
    generalize invQ (cN ratR a) = i at hi i0
    have sR : ratR.mul s (ratR.mul (cN ratR N) i) = ratR.one := by
      refine Eq.trans (b := ratR.mul (ratR.mul s (cN ratR N)) i) ?_ (by rw [e, hi])
      generalize cN ratR N = n
      lib_ring
    refine ⟨M, N, a, ratR.mul s s, ratR.mul (cN ratR N) i, rfl, N1, a1, mn s0 s0, mn (cn N) i0, ?_, ?_, ?_, ?_⟩
    · refine Eq.trans (b := ratR.mul (ratR.mul s (ratR.mul (cN ratR N) i)) (ratR.mul s (ratR.mul (cN ratR N) i))) ?_ (by rw [sR, ratR.one_mul])
      generalize ratR.mul (cN ratR N) i = r
      lib_ring
    · refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR a) i) (cN ratR N)) ?_ (by rw [hi, ratR.one_mul])
      generalize cN ratR N = n
      generalize cN ratR a = a'
      lib_ring
    · have k := mm _ _ _ _ c0 (mn (lz x hx) j0) (ratO.le_refl _) h1
      refine ratO.le_trans _ _ _ k (R2aAbs.leq ratR ratO _ _ ?_)
      refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (M + 1)) j) x) ?_ (by rw [hj, ratR.one_mul])
      generalize cN ratR (M + 1) = v
      lib_ring
    · refine ratO.le_trans _ _ _ (of_cert ratR ratO _ (ratR.mul (ratR.mul (cN ratR (M + 1)) P) η) _ (mn (mn c0 (lz P hP)) (sb h2)) ?_) (R2aAbs.leq ratR ratO _ _ hη)
      unfold ActLow.lam
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (cN ratR (M + 1)) P) η) (ratR.neg (ratR.mul (ratR.add (ratR.mul (ratR.mul (cN ratR (M + 1)) j) x) (ratR.neg (ratR.mul (cN ratR (M + 1)) (ratR.mul s s)))) P))) (by rw [hj, ratR.one_mul]) ?_
      generalize cN ratR (M + 1) = v
      lib_ring

/-- the power of the side -/
theorem pws (x : Nat) (hx : 8 ≤ x) : 4 * ((((x * x) ^ 8) ^ 60) ^ 12 + 1) + 1 ≤ x ^ 11522 := by
  have x1 : 1 ≤ x := Nat.le_trans (by decide) hx
  have e : (((x * x) ^ 8) ^ 60) ^ 12 = x ^ 11520 := by
    rw [show x * x = x ^ 2 from by
      show x * x = 1 * x * x
      rw [Nat.one_mul], CntNum.pwm, CntNum.pwm, CntNum.pwm]
  have e2 : x ^ 11522 = x ^ 11520 * x ^ 2 := WidNum.pwa x 11520 2
  rw [e, e2]
  have p := WidNum.pos x x1 11520
  have q : 64 ≤ x ^ 2 := by
    show 64 ≤ 1 * x * x
    rw [Nat.one_mul]
    exact Nat.mul_le_mul hx hx
  generalize x ^ 11520 = A at p ⊢
  refine Nat.le_trans ?_ (Nat.mul_le_mul (Nat.le_refl A) (Nat.le_trans (by decide : 9 ≤ 64) q))
  have r : 5 ≤ 5 * A := Nat.mul_le_mul (Nat.le_refl 5) p
  refine Nat.le_trans (Nat.le_of_eq (by lib_nat : 4 * (A + 1) + 1 = 4 * A + 5)) (Nat.le_trans (Nat.add_le_add_left r (4 * A)) (Nat.le_of_eq (by lib_nat)))

theorem pw0 (a : Q) (h : ratO.le ratR.zero a) : ∀ n, ratO.le ratR.zero (pwR ratR a n)
  | 0 => o1
  | n + 1 => mn (pw0 a h n) h

theorem pw_mo (a b : Q) (a0 : ratO.le ratR.zero a) (h : ratO.le a b) : ∀ n, ratO.le (pwR ratR a n) (pwR ratR b n)
  | 0 => ratO.le_refl _
  | n + 1 => mm _ _ _ _ (pw0 a a0 n) (ratO.le_trans _ _ _ a0 h) (pw_mo a b a0 h n) h

/-- the last algebra -/
theorem last (Z Z1 U U1 K D t s : Q) (z0 : ratO.le ratR.zero Z) (z1 : ratO.le ratR.zero Z1) (d0 : ratO.le ratR.zero D) (s0 : ratO.le ratR.zero s) (kp : Pos ratR ratO K)
    (a : ratO.le Z (ratR.mul s Z1)) (b : ratO.le U1 (ratR.mul s U)) (u1 : ratO.le ratR.zero U1) (h : ratO.le (ratR.mul (ratR.mul Z1 Z1) K) (ratR.mul t U1)) (ht : ratO.le t (ratR.mul D K)) :
    ratO.le (ratR.mul Z Z) (ratR.mul (ratR.mul (ratR.mul (ratR.mul s s) s) D) U) := by
  have h2 : ratO.le (ratR.mul Z1 Z1) (ratR.mul D U1) := by
    refine LatPow.cnl K _ _ kp (of_cert ratR ratO _ _ _ (an (sb h) (mn u1 (sb ht))) ?_)
    lib_ring
  have a2 := mm _ _ _ _ z0 (mn s0 z1) a a
  refine of_cert ratR ratO _ _ _ (an (sb a2) (an (mn (mn s0 s0) (sb h2)) (mn (mn (mn s0 s0) d0) (sb b)))) ?_
  lib_ring

theorem s0p (z : TwistBox.St) (p : Nat × Nat) : TwistBox.sg F0 z p = ratR.one := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **one box and one coupling** -/
theorem one (C : Q) (s : Nat) (C0 : ratO.le ratR.zero C) (hC : ∀ d, Hd d → ratO.le (Ct 15 d) (ratR.mul (ratR.mul C (pwR ratR (cN ratR d.E) s)) (ratR.mul (Ka 15 (mu d)) (Ka 15 (mu d)))))
    (g : Q) (hg : ratO.le ratR.zero g) (r : Nat) (hb : ratO.le (pwR ratR (cN ratR (2 ^ (r + 3))) 11522) (BandPoly.y g)) :
    ∃ m0, ∀ mo, m0 ≤ mo → ratO.le (ratR.mul (zn (LossSplit.hq (r + 3)) (TwistBox.sg F0) (b2 g) mo) (zn (LossSplit.hq (r + 3)) (TwistBox.sg F0) (b2 g) mo))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul NearLam.s64 NearLam.s64) NearLam.s64) (ratR.mul C (pwR ratR (BandPoly.y g) s))) (zn (LossFall.fq (r + 3)) (TwistBox.sg F0) (b2 g) mo)) := by
  have β0 := b2_nn g hg
  have hx : 8 ≤ 2 ^ (r + 3) := by
    show 8 ≤ 2 ^ r * 2 * 2 * 2
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (WidNum.pos 2 (by decide) r) (Nat.le_refl 2)) (Nat.le_refl 2)) (Nat.le_refl 2)
  -- the coupling
  obtain ⟨hf, hf0⟩ := RatPick.inv 2 (by decide)
  rw [StpPick.c2e] at hf hf0
  generalize invQ (ratR.add ratR.one ratR.one) = i2 at hf hf0
  have hi : ratR.add i2 i2 = ratR.one := by
    rw [← hf]
    lib_ring
  have lb := ratO.le_trans _ _ _ (RatPick.cmo (pws _ hx)) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (CstPow.cn_pw (2 ^ (r + 3)) 11522)) hb)
  rw [SU2Char.cN_add ratR _ 1, CstPow.c1e, cm, ErrNum.c4e] at lb
  unfold BandPoly.y at lb
  have hbe : ratR.mul (b2 g) (ratR.add i2 i2) = b2 g := by
    rw [hi]
    lib_ring
  generalize hβ : b2 g = β at β0 lb hbe ⊢
  have l2b : ratO.le (cN ratR ((((2 ^ (r + 3) * 2 ^ (r + 3)) ^ 8) ^ 60) ^ 12 + 1)) (ratR.mul (ratR.mul β i2) i2) := by
    generalize cN ratR ((((2 ^ (r + 3) * 2 ^ (r + 3)) ^ 8) ^ 60) ^ 12 + 1) = c at lb ⊢
    refine of_cert ratR ratO _ _ _ (mn (mn hf0 hf0) (sb lb)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul β i2) i2) (ratR.neg (ratR.mul (ratR.mul (ratR.add i2 i2) (ratR.add i2 i2)) c))) (by rw [hi, ratR.one_mul, ratR.one_mul]) ?_
    lib_ring
  have s16 : 4 ≤ 2 ^ (r + 3) * 2 ^ (r + 3) := Nat.le_trans (by decide : 4 ≤ 8 * 8) (Nat.mul_le_mul hx hx)
  obtain ⟨W, E, t, w1, w2, x1, x2, h1, h2, t1, ht⟩ := WPick.scale _ _ s16 l2b
  have hW : 65536 ≤ W := Nat.le_trans (Nat.le_trans (by decide : 65536 ≤ (8 * 8) ^ 8) (LamPick.pw_mono _ _ (Nat.mul_le_mul hx hx) 8)) w1
  have W1 : 1 ≤ W := Nat.le_trans (by decide) hW
  have wE : W ≤ E := Nat.le_trans (by
    refine Nat.le_trans (Nat.le_of_eq (Nat.one_mul W).symm) ?_
    show 1 * W ≤ W ^ 59 * W
    exact Nat.mul_le_mul (WidNum.pos W W1 59) (Nat.le_refl W)) w2
  have E1 := Nat.le_trans W1 wE
  have l21 : ratO.le ratR.one (ratR.mul (ratR.mul β i2) i2) := ratO.le_trans _ _ _ (RatPick.one_c (WidNum.pos E E1 12)) x1
  have l0 : ratO.le ratR.zero (ratR.mul β i2) := mn β0 hf0
  have l2l : ratR.add (ratR.mul (ratR.mul β i2) i2) (ratR.mul (ratR.mul β i2) i2) = ratR.mul β i2 := by
    refine Eq.trans (b := ratR.mul (ratR.mul β i2) (ratR.add i2 i2)) (by lib_ring) ?_
    rw [hi]
    lib_ring
  have ll : ratR.add (ratR.mul β i2) (ratR.mul β i2) = β := by
    refine Eq.trans ?_ hbe
    lib_ring
  have yE : ratO.le (cN ratR E) (ratR.add ratR.one β) := by
    have e12 : E ≤ E ^ 12 := by
      refine Nat.le_trans (Nat.le_of_eq (Nat.one_mul E).symm) ?_
      show 1 * E ≤ E ^ 11 * E
      exact Nat.mul_le_mul (WidNum.pos E E1 11) (Nat.le_refl E)
    refine ratO.le_trans _ _ _ (RatPick.cmo e12) (ratO.le_trans _ _ _ x1 ?_)
    refine of_cert ratR ratO _ _ _ (an o1 (an (lz _ l21) l0)) ?_
    refine Eq.trans (b := ratR.add (ratR.add ratR.one (ratR.add (ratR.mul β i2) (ratR.mul β i2))) (ratR.neg (ratR.mul (ratR.mul β i2) i2))) (by rw [ll]) ?_
    generalize ratR.mul (ratR.mul β i2) i2 = q at l2l ⊢
    rw [← l2l]
    lib_ring
  generalize ratR.mul (ratR.mul β i2) i2 = l2 at l2b x1 x2 l21 l2l
  generalize ratR.mul β i2 = l at l0 l2l ll
  -- the boxes
  obtain ⟨T⟩ := TreeAll.all (r + 3 + 1) (r + 3 + 1 + 1)
  obtain ⟨T2⟩ := TreeAll.all (r + 3 + 1 + 1) (r + 3 + 1 + 1)
  obtain ⟨S⟩ := AxOne.sg T
  obtain ⟨S2⟩ := AxOne.sg T2
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5, ⟨k6, k7⟩, k8, k9⟩ := CntNum.cnt (r + 3) W T T2 S S2 hx (by
    refine Nat.le_trans ?_ w1
    generalize 2 ^ (r + 3) = x at hx
    have x1 : 1 ≤ x := Nat.le_trans (by decide) hx
    refine Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (Nat.mul_le_mul x1 (Nat.mul_le_mul x1 (Nat.mul_le_mul x1 x1)))) (Nat.le_of_eq ?_))
    show _ = 1 * (x * x) * (x * x) * (x * x) * (x * x) * (x * x) * (x * x) * (x * x) * (x * x)
    lib_nat)
  have eP := LatExp.nP_e (r + 3 + 1) (r + 3 + 1 + 1)
  have eP2 := LatExp.nP_e (r + 3 + 1 + 1) (r + 3 + 1 + 1)
  have p2 := LatExp.nP2 (r + 3 + 1) (r + 3 + 1 + 1)
  have P1 : ratO.le ratR.one (nP (r + 3 + 1) (r + 3 + 1 + 1)) := by
    rw [eP]
    have q := fun n => WidNum.pos 2 (by decide) n
    exact RatPick.one_c (Nat.mul_le_mul (by decide : 1 ≤ 6) (Nat.mul_le_mul (q (r + 3 + 1)) (Nat.mul_le_mul (q (r + 3 + 1 + 1)) (Nat.mul_le_mul (q (r + 3 + 1 + 1)) (q (r + 3 + 1 + 1))))))
  have q4_1 : ratO.le ratR.one q4 := of_cert ratR ratO _ _ _ (an o1 (an o1 o1)) (by
    unfold BoxLow.q4
    lib_ring)
  have P0 := lz _ P1
  have Pq : ratO.le (ratR.add ratR.one ratR.one) (ratR.mul (nP (r + 3 + 1 + 1) (r + 3 + 1 + 1)) q4) := by
    rw [p2]
    generalize nP (r + 3 + 1) (r + 3 + 1 + 1) = P at P1 P0
    refine of_cert ratR ratO _ _ _ (an (mn (an o1 o1) (sb P1)) (mn (an (an o1 o1) (an o1 (an o1 (an o1 o1)))) P0)) ?_
    unfold BoxLow.q4
    lib_ring
  have l1 : ratO.le ratR.one l := by
    rw [← l2l]
    exact of_cert ratR ratO _ _ _ (an (sb l21) (lz _ l21)) (by lib_ring)
  obtain ⟨M, p1, q1, io, R, hM, hp1, hq1, i0, R0, hR, hpq, g1, g2⟩ := lams l _ (W ^ 7) (WidNum.pos W W1 7) l1 (ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ o1 (by lib_ring)) Pq)
  have g3 : ratO.le (ratR.mul (ratR.add l (ratR.neg (lam io M))) (ratR.mul (nP (r + 3 + 1) (r + 3 + 1 + 1)) q4)) ratR.one := by
    refine ratO.le_trans _ _ _ (mm _ _ _ _ (sb g1) (mn (by
      rw [p2]
      exact an P0 P0) (lz _ q4_1)) (ratO.le_refl _) (mm _ _ _ _ P0 (lz _ q4_1) ?_ (ratO.le_refl _))) g2
    rw [p2]
    exact of_cert ratR ratO _ _ _ P0 (by
      generalize nP (r + 3 + 1) (r + 3 + 1 + 1) = P
      lib_ring)
  have g4 : ratO.le l2 (lam io M) := by
    have a := ratO.le_trans _ _ _ (mm _ _ _ _ (sb g1) (ratO.le_trans _ _ _ (an o1 o1) Pq) (ratO.le_refl _) Pq) g2
    generalize lam io M = u at a ⊢
    rw [← l2l] at a
    refine of_cert ratR ratO _ _ _ (mn hf0 (an (an (sb a) (sb l21)) (lz _ l21))) ?_
    refine Eq.trans (b := ratR.mul (ratR.add i2 i2) (ratR.add u (ratR.neg l2))) (by rw [hi, ratR.one_mul]) ?_
    lib_ring
  have L0 := ratO.le_trans _ _ _ (lz _ l21) g4
  have x3 : ratO.le (lam io M) (cN ratR (8192 * E ^ 12)) := by
    refine ratO.le_trans _ _ _ g1 ?_
    rw [← l2l]
    refine ratO.le_trans _ _ _ (mm _ _ _ _ (an o1 o1) (cn (4096 * E ^ 12)) (ratO.le_refl (ratR.add ratR.one ratR.one)) x2 |> fun h => ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) h) (R2aAbs.leq ratR ratO _ _ ?_)
    rw [← StpPick.c2e, ← cm]
    refine congrArg (cN ratR) ?_
    generalize E ^ 12 = e
    lib_nat
  obtain ⟨y, z, hy, hz, y0, z0, z1, yb, lo, hl⟩ := WPick.yz _ W E hW w2 (ratO.le_trans _ _ _ x1 g4) x3
  have cy := CntNum.cy W y hy y0
  -- the data of the constants
  have hd : Hd ⟨W, E, T2.v, y, z⟩ := ⟨⟨W1, wE⟩, hz, ⟨y0, z0, z1⟩, yb, cy _ k5⟩
  obtain ⟨_, _, _, ha⟩ := CstPow.ka 15
  obtain ⟨_, _, _, hk⟩ := CstPow.kd 15
  have k0 := (ha _ hd).1
  have kd0 := (hk _ hd).1
  have ka1 := CstPow.ka_1 15 _ hd
  have me := CstPow.mu_e _ hd
  have hCd := hC _ hd
  have kp := LatShift.pos_r _ _ (mn (mn (cn _) (cn _)) (mn (cn _) (cn _))) ka1
  -- the classes
  obtain ⟨nt, qt, ent, hqt⟩ := BoxHol.rg (r + 3 + 1)
  obtain ⟨ns, qs, ens, hqs⟩ := BoxHol.rg (r + 3 + 1 + 1)
  rw [LinkNum.nj_two] at ent ens
  have two2 : 1 + 1 ≤ 2 ^ (r + 3) := Nat.le_trans (by decide) hx
  have b1 : 1 ≤ S.b := by
    rw [LatExp.b_e S]
    exact Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_add_right _ _)
  obtain ⟨m1, hm1⟩ := LatLoss.loss S S2 (TwistBox.sg F0) s0p W E t (S.b + S2.b) y z hy hz y0 z0 z1 yb hW h1 h2 t1 ht k3 (Nat.le_add_right _ _) b1 (Nat.le_add_left _ _)
    io i0 R R0 hR M (Nat.le_of_eq hM) (Nat.le_trans (CntNum.wm W hW) (Nat.le_of_eq hM.symm)) lo hl
    (by
      rw [eP]
      exact cy _ k6) (by
      rw [eP2]
      exact cy _ k7) (cy _ k1) (RatPick.cmo k2)
    nt ns qt qs hqt hqs (2 ^ (r + 3 + 1 + 1)) (by
      rw [ent]
      exact CntNum.p2 (Nat.le_succ _)) (Nat.le_of_eq ens)
    (CntNum.sq6 W y z hy y0 z0 z1 yb _ k8) (CntNum.sq6 W y z hy y0 z0 z1 yb _ k9) (cn _) (cn _)
    15 (2 ^ r) (2 ^ (r + 3)) (by
      rw [LinkNum.nj_two]
      show 2 ^ r * 2 * 2 * 2 * 2 = (15 + 1) * 2 ^ r
      generalize 2 ^ r = u
      lib_nat) (by
      show 4 * 2 ^ r + 4 * 2 ^ r ≤ 2 ^ r * 2 * 2 * 2
      generalize 2 ^ r = u
      exact Nat.le_of_eq (by lib_nat)) (by
      rw [LinkNum.nj_two]
      show 2 ^ (r + 3) * 2 = _
      generalize 2 ^ (r + 3) = u
      lib_nat) (cN ratR (E ^ 4)) (cn _) (by
      have n2 : ratO.le (ratR.add ratR.one ratR.one) (cN ratR (2 ^ (r + 3) + 2 ^ (r + 3))) := by
        rw [← StpPick.c2e]
        exact RatPick.cmo (Nat.le_trans two2 (Nat.le_add_right _ _))
      have n4 := mm _ _ _ _ (an o1 o1) (ratO.le_trans _ _ _ (an o1 o1) n2) n2 n2
      have n5 := mm _ _ _ _ o1 (ratO.le_trans _ _ _ (mn (an o1 o1) (an o1 o1)) n4) me n4
      refine ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) n5) (R2aAbs.leq ratR ratO _ _ ?_)
      · unfold GaussLoss.fo GaussLoss.tw
        lib_ring
      · unfold CstPow.mu
        generalize cN ratR (2 ^ (r + 3) + 2 ^ (r + 3)) = a
        generalize cN ratR (E ^ 4) = b
        generalize m y z 223 4 = c
        lib_ring)
    (CntNum.cm5 W y z hy y0 z0 z1 yb _ k5) k0 kd0 (Nat.le_trans k4 (by
      show W ≤ 1 * W * W
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one W).symm) (Nat.mul_le_mul (Nat.le_refl W) W1))) w2 p1 q1 hp1 hq1 hpq
    (CntNum.dln W E t S2.b hW h1 h2 t1 ht (Nat.le_trans (Nat.le_add_left _ _) k3))
  obtain ⟨m2, hm2⟩ := NearLam.near S (TwistBox.sg F0) s0p l (lam io M) L0 g1 g3
  obtain ⟨m3, hm3⟩ := NearLam.near S2 (TwistBox.sg F0) s0p l (lam io M) L0 g1 g2
  rw [ll] at hm2 hm3
  refine ⟨m1 + (m2 + m3), fun mo hmo => ?_⟩
  have r1 := hm1 mo (Nat.le_trans (Nat.le_add_right _ _) hmo)
  have r2 := (hm2 mo (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ m1)) hmo)).1
  have r3 := (hm3 mo (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ m1)) hmo)).2
  have bq := LossSplit.hq_big (r + 3)
  have bf := LossFall.fq_big (r + 3)
  have ye := pw_mo _ _ (cn E) yE s
  have hCe : ratO.le (Ct 15 ⟨W, E, T2.v, y, z⟩) (ratR.mul (ratR.mul C (pwR ratR (ratR.add ratR.one β) s)) (ratR.mul (Ka 15 (mu ⟨W, E, T2.v, y, z⟩)) (Ka 15 (mu ⟨W, E, T2.v, y, z⟩)))) :=
    ratO.le_trans _ _ _ hCd (mm _ _ _ _ (mn C0 (pw0 _ (cn E) s)) (mn k0 k0) (mm _ _ _ _ C0 (ratO.le_trans _ _ _ (pw0 _ (cn E) s) ye) (ratO.le_refl _) ye) (ratO.le_refl _))
  have yy : BandPoly.y g = ratR.add ratR.one β := by
    rw [← hβ]
    rfl
  rw [yy]
  exact last _ _ _ _ _ _ _ _ (lz _ (GSeq.zn_low _ bq _ _ _)) (lz _ (GSeq.zn_low _ bq _ (ratR.add (lam io M) (lam io M)) mo)) (mn C0 (pw0 _ (an o1 β0) s)) NearLam.s64_0 (LatPow.pp_mul _ _ kp kp)
    r2 r3 (lz _ (GSeq.zn_low _ bf _ (ratR.add (lam io M) (lam io M)) mo)) r1 hCe

/-- **BandP: the loss is at most a power of the coupling where β is at least a power of the side** -/
theorem fin : ∃ (C : Q) (s : Nat), ratO.le ratR.zero C ∧ BandP C s 11522 3 := by
  obtain ⟨C, s, C0, hC⟩ := CstPow.main 15
  refine ⟨ratR.mul (ratR.mul (ratR.mul NearLam.s64 NearLam.s64) NearLam.s64) C, s, mn (mn (mn NearLam.s64_0 NearLam.s64_0) NearLam.s64_0) C0, fun g hg k hk hb => ?_⟩
  obtain ⟨r, er⟩ := BasePlain.le_ex 3 k hk
  have er' : k = r + 3 := er.trans (Nat.add_comm 3 r)
  subst er'
  obtain ⟨m0, h⟩ := one C s C0 hC g hg r hb
  intro δ hδ
  refine ⟨m0, fun i => ?_⟩
  have a := h (m0 + i) (Nat.le_add_right _ _)
  refine ratO.le_trans _ _ _ a (of_cert ratR ratO _ _ _ hδ.1 ?_)
  show ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.mul NearLam.s64 NearLam.s64) NearLam.s64) C) (pwR ratR (BandPoly.y g) s)) (zn (LossFall.fq (r + 3)) (TwistBox.sg F0) (b2 g) (m0 + i))) δ) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul NearLam.s64 NearLam.s64) NearLam.s64) (ratR.mul C (pwR ratR (BandPoly.y g) s))) (zn (LossFall.fq (r + 3)) (TwistBox.sg F0) (b2 g) (m0 + i)))) = δ
  generalize zn (LossFall.fq (r + 3)) (TwistBox.sg F0) (b2 g) (m0 + i) = u
  generalize pwR ratR (BandPoly.y g) s = v
  generalize NearLam.s64 = w
  lib_ring

end BandFin
#print axioms BandFin.ps
#print axioms BandFin.lz
#print axioms BandFin.lams
#print axioms BandFin.pws
#print axioms BandFin.pw_mo
#print axioms BandFin.last
#print axioms BandFin.s0p
#print axioms BandFin.one
#print axioms BandFin.fin
#print axioms BandFin.pw0
