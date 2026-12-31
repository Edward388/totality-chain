/-
  ym/ZlNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15fg): **the condition zl of ym/LatWt.lat for the chosen numbers**.
  The mean of the weight is bounded from below by ym/BoxFloor.low with its own function of a cell: u₃ = y^724 z^12, k₃ = E^12 W^4, s₃ = 2 y^362 z^6, which do not depend on the grid.
    low_n   the number a = λ P (4 s₃)² has 2 a ≤ 1
    zl      **the condition zl**: it is enough that S₀ ≥ d + 2, 20 KK 2^b A^b ≤ 2^d, 2 A^b ≤ 2^k₄ with A = (k₃ k₄ + 2)², and 2^(d+1) G^n ≤ 2^k₂ for the n = 3 b coordinates
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ConNum

namespace ZlNum

open YMChain (Pos)
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open SU2Char (cN)
open LinkIntegral (pwR)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm pl pl_nn)
open PeakSum (cn)
open OneRat (cm)
open StpPick (c2e)
open ExpGain (ex ex_nn)
open LinkMass (ck)
open AxOne hiding ex
open TreeAll
open SliceGp (Un unG)
open GaussSum (sm)
open CubeMono (I)
open PolyInv (Ri Li)
open LinkInv (Pd wn ln)
open PivGau (JJ)
open PivGrid (J1)
open GridCfg (fw pts)
open ActLow (lam)
open BoxLow (nP q4)
open MonNum (m m_mul nn mono)

/-- the distance s₃ -/
def s3 (y z : Q) : Q := ratR.add (m y z 362 6) (m y z 362 6)

section
variable (y z : Q) (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one) (yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one)
  (l P : Q) (l0 : ratO.le ratR.zero l) (P0 : ratO.le ratR.zero P) (hl : ratO.le (ratR.mul l (m y z 721 12)) ratR.one) (hP : ratO.le (ratR.mul P y) ratR.one)

include y0 z0 z1 yb l0 P0 hl hP in
theorem low_n : ratO.le (ratR.add (ratR.mul l (ratR.mul P (ratR.mul (BoxFloor.s4 (s3 y z)) (BoxFloor.s4 (s3 y z))))) (ratR.mul l (ratR.mul P (ratR.mul (BoxFloor.s4 (s3 y z)) (BoxFloor.s4 (s3 y z)))))) ratR.one := by
  have p := ErrNum.pay y z y0 z0 yb 128 (by decide) 723 12
  have c := ErrNum.cube y z y0 z0 z1 yb l P l0 P0 hl hP 1 0
  have w := ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 (ExpProdTail.mul_le_l ratR ratO _ P0 p)) c
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) w
  rw [show (128 : Nat) = 2 * (4 * 16) from rfl, cm, cm, c2e, ErrNum.c4e, ErrNum.c16e]
  show _ = ratR.mul l (ratR.mul P (ratR.mul _ (m y z 724 12)))
  rw [← show ratR.mul (m y z 362 6) (m y z 362 6) = m y z 724 12 from m_mul y z 362 6 362 6]
  unfold s3 BoxFloor.s4
  generalize m y z 362 6 = q
  lib_ring
end

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)
variable (wq : Un ratR → Q) (lq : List (Un ratR)) (Dq : Nat) (wp : ∀ x, ratO.le ratR.zero (wq x)) (w1 : sm ratR wq lq = ratR.one) (hinv : ∀ f, Pd Dq f → Ri ratR (unG ratR) wq lq f ∧ Li ratR (unG ratR) wq lq f) (hx : ChiExp.Exa wq lq Dq)
  (W E : Nat) (y z : Q) (hy : ratR.mul (cN ratR W) y = ratR.one) (hz : ratR.mul (cN ratR E) (m y z 60 1) = ratR.one)
  (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one) (yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one)
  (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (hl : ratO.le (ratR.mul (lam io M) (m y z 721 12)) ratR.one) (hP : ratO.le (ratR.mul (nP i j) y) ratR.one)
  (K' S0 : Q) (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K') (hS : ratO.le S0 K')

include wp w1 hinv hx hy hz y0 z0 z1 yb i0 hl hP hK hS in
set_option maxHeartbeats 1000000 in
/-- **the condition zl** -/
theorem zl (n d k4 KK k k2 G : Nat) (hkk : E ^ 12 * W ^ 4 * k4 ≤ Dq) (hk : k ≤ Dq) (KK1 : 1 ≤ KK) (hd : ratO.le (cN ratR (d + 2)) S0) (hn : ratO.le (ratR.add K' K') (cN ratR (n + 1)))
    (h20 : 20 * (KK * 2 ^ S.b * ((E ^ 12 * W ^ 4 * k4 + 2) * (E ^ 12 * W ^ 4 * k4 + 2)) ^ S.b) ≤ 2 ^ d) (h4 : 2 * ((E ^ 12 * W ^ 4 * k4 + 2) * (E ^ 12 * W ^ 4 * k4 + 2)) ^ S.b ≤ 2 ^ k4)
    (hG : 2 * (2 ^ d * G ^ (T.b + S.b)) ≤ 2 ^ k2)
    (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratR.mul δ (pwR ratR (ratR.add ratR.one ratR.one) k2) = ratR.one)
    (S1 R : Q) (s0 : ratO.le ratR.zero S1) (s1 : ratO.le ratR.one (ratR.mul (ratR.add ratR.one ratR.one) S1)) (hR : ratR.add R R = pl S1 S.b)
    (hh : ratO.le (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ck wq lq k)))) (ratR.mul (ratR.add ratR.one ratR.one) S1)) :
    ratO.le (ratR.add (ratR.add (ratR.mul (cN ratR KK) (ratR.add (ratR.mul (ratR.mul (ex (n + (d + 1)) (ratR.add K' (ratR.neg S0))) (JJ (J1 G) (T.b + S.b) (fun _ => ratR.one))) (pwR ratR (ck wq lq k) S.b)) (ratR.mul δ (ratR.mul (cN ratR (pts G (T.b + S.b)).length) (ex (n + (d + 1)) K'))))) (ratR.mul R (ex (n + (d + 1)) (ratR.add K' (ratR.neg S0)))))
        (ratR.add (ratR.mul (cN ratR KK) (ratR.add (ratR.mul (ratR.mul (ex (n + (d + 1)) (ratR.add K' (ratR.neg S0))) (JJ (J1 G) (T.b + S.b) (fun _ => ratR.one))) (pwR ratR (ck wq lq k) S.b)) (ratR.mul δ (ratR.mul (cN ratR (pts G (T.b + S.b)).length) (ex (n + (d + 1)) K'))))) (ratR.mul R (ex (n + (d + 1)) (ratR.add K' (ratR.neg S0))))))
      (ratR.mul R (I ratR (wn wq S.b) (ln lq S.b) (fw S (n + (d + 1)) (lam io M) K'))) := by
  have l0 : ratO.le ratR.zero (lam io M) := mn (cn (M + 1)) i0
  have P0 : ratO.le ratR.zero (nP i j) := cn _
  have u0 := nn y z y0 z0 724 12
  have q0 := nn y z y0 z0 362 6
  have hu : ratR.mul (cN ratR (E ^ 12 * W ^ 4)) (m y z 724 12) = ratR.one := by
    have a := WidNum.e_pw E y z hz 12
    have b := WidNum.w_pw W y z hy 4
    change ratR.mul (cN ratR (E ^ 12)) (m y z 720 12) = ratR.one at a
    rw [cm, ← show ratR.mul (m y z 720 12) (m y z 4 0) = m y z 724 12 from m_mul y z 720 12 4 0]
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (E ^ 12)) (m y z 720 12)) (ratR.mul (cN ratR (W ^ 4)) (m y z 4 0))) ?_ (by rw [a, b, ratR.one_mul])
    generalize cN ratR (E ^ 12) = p
    generalize cN ratR (W ^ 4) = q
    generalize m y z 720 12 = r
    generalize m y z 4 0 = s
    lib_ring
  have hs : ratR.add (ratR.add (m y z 724 12) (m y z 724 12)) (ratR.add (m y z 724 12) (m y z 724 12)) = ratR.mul (s3 y z) (s3 y z) := by
    rw [← show ratR.mul (m y z 362 6) (m y z 362 6) = m y z 724 12 from m_mul y z 362 6 362 6]
    unfold s3
    generalize m y z 362 6 = q
    lib_ring
  have a2 := low_n y z y0 z0 z1 yb (lam io M) (nP i j) l0 P0 hl hP
  have a0 : ratO.le ratR.zero (ratR.mul (lam io M) (ratR.mul (nP i j) (ratR.mul (BoxFloor.s4 (s3 y z)) (BoxFloor.s4 (s3 y z))))) := by
    have t0 : ratO.le ratR.zero (s3 y z) := an q0 q0
    have t4 : ratO.le ratR.zero (BoxFloor.s4 (s3 y z)) := an (an (an t0 t0) t0) t0
    exact mn l0 (mn P0 (mn t4 t4))
  obtain ⟨i4, i40⟩ := RatPick.inv (2 ^ k4) (WidNum.pos 2 (by decide) k4)
  rw [WidNum.cpw 2 k4, c2e, ratR.mul_comm] at i4
  rw [WidNum.cpw 2 k4, c2e] at i40
  generalize LibRat.invQ (pwR ratR (ratR.add ratR.one ratR.one) k4) = δ3 at i4 i40
  have two1 : ratO.le ratR.one (cN ratR (d + 2)) := RatPick.one_c (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 d))
  generalize hae : ratR.mul (lam io M) (ratR.mul (nP i j) (ratR.mul (BoxFloor.s4 (s3 y z)) (BoxFloor.s4 (s3 y z)))) = a at a2 a0
  have a1 : ratO.le a ratR.one := of_cert ratR ratO _ _ _ (an (sb a2) a0) (by lib_ring)
  have aK : ratO.le a K' := ratO.le_trans _ _ _ a1 (ratO.le_trans _ _ _ two1 (ratO.le_trans _ _ _ hd hS))
  have F := BoxFloor.low S io i0 M (n + d) K' hK (E ^ 12 * W ^ 4) k4 (m y z 724 12) (s3 y z) u0 (an q0 q0) (R2aAbs.leq ratR ratO _ _ hu.symm) (R2aAbs.leq ratR ratO _ _ hs) a (R2aAbs.leq ratR ratO _ _ hae) aK δ3 i40 i4 wq lq Dq wp w1 hinv hkk
  change ratO.le (ratR.mul (ex (n + (d + 1)) (ratR.add K' (ratR.neg a))) _) (I ratR (wn wq S.b) (ln lq S.b) (fw S (n + (d + 1)) (lam io M) K')) at F
  have A1 := CkMono.pwm ratR.one _ o1 (ConNum.ck_lo wq lq Dq w1 hx _ hkk) S.b
  rw [LinkIntegral.pw_one', WidNum.pw_m, ← WidNum.cpw] at A1
  have A2 := ConNum.dl wq lq Dq w1 hx _ hkk S.b k4 h4 δ3 i40 i4
  have K0 : ratO.le ratR.zero K' := ratO.le_trans _ _ _ a0 aK
  have S00 : ratO.le ratR.zero S0 := ratO.le_trans _ _ _ (cn _) hd
  have g1 := ConNum.ex_g K' S0 a d hS (by
    refine ratO.le_trans _ _ _ ?_ hd
    show ratO.le _ (ratR.add ratR.one (cN ratR (d + 1)))
    refine of_cert ratR ratO _ _ _ (sb a1) ?_
    generalize cN ratR (d + 1) = c
    lib_ring) n (ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (an S00 S00) (by lib_ring)) hn)
  have g2 := ConNum.ex_h K' a (n + (d + 1)) a0 a2 aK
  have E0 := ex_nn (n + (d + 1)) _ (sb hS)
  have Ea := ex_nn (n + (d + 1)) _ (sb aK)
  have EK := ex_nn (n + (d + 1)) _ K0
  have ckk := (by
    have t := ConNum.ck_lo wq lq Dq w1 hx k hk
    have c := cn ((k + 2) * (k + 2))
    cases ratO.le_total ratR.zero (ck wq lq k) with
    | inl h => exact h
    | inr h =>
      have t' := ratO.le_trans _ _ _ t (of_cert ratR ratO _ _ _ (mn c (sb h)) (?_ : ratR.add ratR.zero (ratR.neg (ratR.mul (cN ratR ((k + 2) * (k + 2))) (ck wq lq k))) = _))
      · exact absurd (ratO.le_antisymm _ _ t' o1) HaarGenS.one_ne
      · generalize ck wq lq k = x
        lib_ring : ratO.le ratR.zero (ck wq lq k))
  have L1 := ConNum.len G S.b (T.b + S.b) (ConNum.three S) (ck wq lq k) S1 ckk hh
  have P1 := CkMono.pwm ratR.one _ o1 s1 S.b
  rw [LinkIntegral.pw_one', WidNum.pw_m, ← c2e, ← WidNum.cpw 2 S.b, ← CellRat.pl_pw S1 S.b] at P1
  have eL : cN ratR (pts G (T.b + S.b)).length = JJ (J1 G) (T.b + S.b) (fun _ => ratR.one) := by rw [GridCfg.pts_n, GridCfg.sm_pts]
  have G1 := RatPick.cmo hG
  rw [cm, cm, WidNum.cpw G, ← ConNum.jj1, ← eL, WidNum.cpw 2 k2, c2e] at G1
  have H20 := RatPick.cmo h20
  rw [show (20 : Nat) = 2 * 10 from rfl, cm, cm, cm, cm, c2e] at H20
  have KB1 : ratO.le ratR.one (ratR.mul (cN ratR KK) (cN ratR (2 ^ S.b))) := by
    rw [← cm]
    exact RatPick.one_c (Nat.mul_le_mul KK1 (WidNum.pos 2 (by decide) S.b))
  have L0 := cn (pts G (T.b + S.b)).length
  rw [← eL] at L1 ⊢
  refine ConNum.zl_a (cN ratR KK) (cN ratR (2 ^ S.b)) (pl S1 S.b) R _ _ _ _ _ _ _ (2 ^ d) (WidNum.pos 2 (by decide) d) KB1 (cn KK) hR (pl_nn S1 s0 S.b) L1 P1 E0 Ea g1 ?_ F ?_ (cn _)
  · generalize ex (n + (d + 1)) K' = x at g2 EK ⊢
    generalize ex (n + (d + 1)) (ratR.add K' (ratR.neg a)) = e at g2 Ea ⊢
    generalize cN ratR (pts G (T.b + S.b)).length = L at G1 L0 ⊢
    have c0 := cn (2 ^ d)
    generalize cN ratR (2 ^ d) = c at G1 c0 ⊢
    generalize pwR ratR (ratR.add ratR.one ratR.one) k2 = t at G1 hδ
    refine of_cert ratR ratO _ _ _ (an (mn (mn c0 (mn δ0 L0)) (sb g2)) (mn (mn δ0 Ea) (sb G1))) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul δ t) e) (ratR.neg (ratR.mul c (ratR.mul δ (ratR.mul L x))))) (by rw [hδ, ratR.one_mul]) ?_
    lib_ring
  · have c0 := cn (2 ^ d)
    have n0 := cn (((E ^ 12 * W ^ 4 * k4 + 2) * (E ^ 12 * W ^ 4 * k4 + 2)) ^ S.b)
    have T0 := mn (cn 10) (mn (cn KK) (cn (2 ^ S.b)))
    generalize pwR ratR (ck wq lq (E ^ 12 * W ^ 4 * k4)) S.b = v at A1 A2 ⊢
    generalize cN ratR (((E ^ 12 * W ^ 4 * k4 + 2) * (E ^ 12 * W ^ 4 * k4 + 2)) ^ S.b) = r at A1 H20 n0
    generalize cN ratR (2 ^ d) = c at c0 H20 ⊢
    generalize cN ratR 10 = t at T0 H20 ⊢
    generalize cN ratR KK = k0 at T0 H20 ⊢
    generalize cN ratR (2 ^ S.b) = b0 at T0 H20 ⊢
    have v0 : ratO.le ratR.zero v := ratO.le_trans _ _ _ (an i40 i40) A2
    refine ErrNum.hv _ _ (of_cert ratR ratO _ _ _ (an (an (mn v0 (sb H20)) (mn c0 (sb A2))) (an (mn T0 (sb A1)) (mn T0 (sb A1)))) ?_)
    lib_ring
end

end ZlNum
#print axioms ZlNum.low_n
#print axioms ZlNum.zl
