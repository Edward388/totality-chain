/-
  ym/LatLoss — T45, CL1-b3 (Band0, region of BandP, step 47m-15fm): **the partition functions of the box and of the box doubled in time**.
    loss       **Z(box)² a ≤ C Z(box doubled in time) at all large orders**, a and C explicit: C = Kt (2K)² (2 U) with the numbers of ym/LatGau
  The conditions are inequalities for the numbers W, E, t, n, M, the coupling between E^12 and W E^12, and R a quotient of natural numbers.
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatShift

namespace LatLoss


open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open AxOne hiding ex
open FreeLnk
open GridBox hiding mv
open CurlMove (m1)
open PlaqMove (Nb)
open SliceGp (Un Cf unG cfG)
open SU2Char (cN)
open LinkIntegral (pwR)
open PivAdd (PD pd ok)
open PivFun (Is su fe)
open CellDbl (pvs)
open PivGau (Vn JJ)
open PivGrid (J1 Wi)
open ExpGain (ex ex_nn)
open TreeExp (T4 cp)
open ActLow (as lam)
open ActUp (Qa)
open ExpWei (xv)
open BoxLow (nP q4)
open BoxTurn (yt)
open CurvUp (et)
open TorCurl (n2 pm)
open GridCfg (yc tv fw pts de)
open BasePlain (bs)
open BmpMean (gf)
open PivRan (Kc)
open BoxAt (u1)
open BoxHol (Rg)
open BaseAny (c1 c2)
open TorBase (Bd)
open GaussSum (sm)
open CubeMono (I)
open PolyInv (Ri Li)
open LinkInv (Pd wn ln)
open SmallPt (pp kk)
open LibRat (invQ)
open UVRec (of_cert)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm pl pl_nn)
open PeakSum (cn)
open OneRat (cm)
open MonNum (m m_mul nn mono)
open LinkMass (ck)
open NumSys (nj)
open TreeMass (Cm)
open BoxTwo (Ka)
open BoxAny (Kd)
open YMChain (Pos)
open BoxTurn (Ad)
open RadMom (ab)
open GSeq (zn od)
open TwistBox (St)
open LatExp (s16)


section
variable {i j : Nat} {T : Trs i (j + 1)} {T2 : Trs (i + 1) (j + 1)} (S : Sg T) (S2 : Sg T2)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
/-- **the loss of the lattice, for the partition functions** -/
theorem loss (σ : St → Nat × Nat → Q) (hσ : ∀ z p, σ z p = ratR.one)
    -- the scales
    (W E t n : Nat) (y z : Q) (hy : ratR.mul (cN ratR W) y = ratR.one) (hz : ratR.mul (cN ratR E) (m y z 60 1) = ratR.one)
    (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one) (yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one)
    (hW : 65536 ≤ W) (h1 : W ≤ 2 ^ t) (h2 : E ≤ 2 ^ t) (t1 : 16 ≤ t) (ht : t ≤ W) (hn : n ≤ W) (hb : S.b ≤ n) (b1 : 1 ≤ S.b) (hb2 : S2.b ≤ n)
    -- the coupling
    (io : Q) (i0 : ratO.le ratR.zero io) (R : Q) (R0 : ratO.le ratR.zero R) (hR : ratR.mul io (ratR.mul R R) = ratR.one) (M : Nat) (hM : M + 1 ≤ W ^ 7) (hM2 : 2 * ((W ^ 3 + 2) * (W ^ 3 + 2)) ≤ M + 1)
    (lo : ratO.le ratR.one (ratR.mul (lam io M) (m y z 720 12))) (hl : ratO.le (ratR.mul (lam io M) (m y z 721 12)) ratR.one)
    -- the counts
    (hP : ratO.le (ratR.mul (nP i (j + 1)) y) ratR.one) (hP2 : ratO.le (ratR.mul (nP (i + 1) (j + 1)) y) ratR.one) (hc : ratO.le (ratR.mul (cN ratR (T.b + S.b)) y) ratR.one) (hc2 : ratO.le (cN ratR (T2.b + S2.b)) (cN ratR W))
    -- the classes of the holonomies
    (nt ns : Nat) (qt : HalfOb.Pt i → Nat) (qs : HalfOb.Pt (j + 1) → Nat) (hqt : Rg i nt qt) (hqs : Rg (j + 1) ns qs) (L : Nat) (hN : nt + 1 ≤ L) (hNs : ns + 1 ≤ L)
    (hc1 : ratO.le (ratR.mul (c1 T L) (m y z 6 0)) ratR.one) (hc2' : ratO.le (ratR.mul (c2 L) (m y z 6 0)) ratR.one) (hc10 : ratO.le ratR.zero (c1 T L)) (hc20 : ratO.le ratR.zero (c2 L))
    -- the sides
    (p g nh : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ nh) (hnn : nj i 1 = nh + nh) (c : Q) (c0 : ratO.le ratR.zero c)
    (hcc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (nh + nh)) (cN ratR (nh + nh))) (m y z 223 4))))
    (hCm : ratO.le (ratR.mul (Cm 4 (T2.v + T2.v)) (m y z 5 0)) ratR.one) (k0 : ratO.le ratR.zero (Ka p (m y z 223 4))) (C0 : ratO.le ratR.zero (Kd p T2.v (m y z 223 4) c))
    (hn2 : 280 * n ≤ W ^ 2) (hE : W ^ 60 ≤ E) (p1 q1 : Nat) (hp1 : 1 ≤ p1) (hq1 : 1 ≤ q1) (hpq : ratR.mul (cN ratR q1) R = cN ratR p1)
    (dln : 2 * ((E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + 2) * (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + 2)) ^ S2.b ≤ 2 ^ (W ^ 4)) :
    ∃ m0, ∀ mo, m0 ≤ mo → ratO.le (ratR.mul (ratR.mul (zn (SiteNum.dm i (j + 1)) σ (ratR.add (lam io M) (lam io M)) mo) (zn (SiteNum.dm i (j + 1)) σ (ratR.add (lam io M) (lam io M)) mo)) (ratR.mul (Ka p (m y z 223 4)) (Ka p (m y z 223 4))))
      (ratR.mul (ratR.mul LatShift.Kt (ratR.mul (ratR.mul (ratR.add (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4))) (ratR.add (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4)))) (ratR.mul (LatShift.Uu W (Kd p T2.v (m y z 223 4) c) (Ka p (m y z 223 4)) (ratR.add Kc (m y z 223 4))) (ratR.add ratR.one ratR.one))))
        (zn (SiteNum.dm (i + 1) (j + 1)) σ (ratR.add (lam io M) (lam io M)) mo)) := by
  have q := nn y z y0 z0
  have W1 : 1 ≤ W := Nat.le_trans (by decide) hW
  have E1 : 1 ≤ E := Nat.le_trans (WidNum.pos W W1 60) hE
  have l0 : ratO.le ratR.zero (lam io M) := mn (cn (M + 1)) i0
  have P0 : ratO.le ratR.zero (nP i (j + 1)) := cn _
  obtain ⟨hf, hf0⟩ := RatPick.inv 2 (by decide)
  rw [StpPick.c2e] at hf hf0
  generalize invQ (ratR.add ratR.one ratR.one) = i2 at hf hf0
  have hi : ratR.add i2 i2 = ratR.one := by
    rw [← hf]
    lib_ring
  have p20 := LatExp.nP2 i (j + 1)
  -- the constants in the exponents
  have pp0 : ratO.le ratR.zero (ratR.mul (lam io M) (ratR.add (nP i (j + 1)) (nP i (j + 1)))) := mn l0 (an P0 P0)
  have e4 : ratR.mul (lam io M) (ratR.mul (nP i (j + 1)) q4) = ratR.add (ratR.mul (lam io M) (ratR.add (nP i (j + 1)) (nP i (j + 1)))) (ratR.mul (lam io M) (ratR.add (nP i (j + 1)) (nP i (j + 1)))) := by
    unfold BoxLow.q4
    generalize lam io M = l
    generalize nP i (j + 1) = P
    lib_ring
  have e2p : ratR.mul (lam io M) (ratR.add (nP (i + 1) (j + 1)) (nP (i + 1) (j + 1))) = ratR.add (ratR.mul (lam io M) (ratR.add (nP i (j + 1)) (nP i (j + 1)))) (ratR.mul (lam io M) (ratR.add (nP i (j + 1)) (nP i (j + 1)))) := by
    rw [p20]
    generalize lam io M = l
    generalize nP i (j + 1) = P
    lib_ring
  have e42 : ratR.mul (lam io M) (ratR.mul (nP (i + 1) (j + 1)) q4) = ratR.add (ratR.add (ratR.mul (lam io M) (ratR.add (nP i (j + 1)) (nP i (j + 1)))) (ratR.mul (lam io M) (ratR.add (nP i (j + 1)) (nP i (j + 1))))) (ratR.add (ratR.mul (lam io M) (ratR.add (nP i (j + 1)) (nP i (j + 1)))) (ratR.mul (lam io M) (ratR.add (nP i (j + 1)) (nP i (j + 1))))) := by
    rw [p20]
    unfold BoxLow.q4
    generalize lam io M = l
    generalize nP i (j + 1) = P
    lib_ring
  generalize hpp : ratR.mul (lam io M) (ratR.add (nP i (j + 1)) (nP i (j + 1))) = pp at pp0 e4 e2p e42
  have s0 : ratO.le ratR.zero (cN ratR (W ^ 3)) := cn _
  have a0 : ratO.le ratR.zero (ratR.mul (cN ratR (M + 1)) (cN ratR W)) := mn (cn _) (cn _)
  have hac : ratO.le (ratR.mul (cN ratR (M + 1)) (cN ratR (T2.b + S2.b))) (ratR.mul (cN ratR (M + 1)) (cN ratR W)) := mm _ _ _ _ (cn _) (cn _) (ratO.le_refl _) hc2
  generalize ratR.mul (cN ratR (M + 1)) (cN ratR W) = a at a0 hac
  generalize hs3 : cN ratR (W ^ 3) = s3 at s0
  have d0 : ratO.le ratR.zero (ratR.add pp s3) := an pp0 s0
  have K0 : ratO.le ratR.zero (ratR.add (ratR.add pp s3) pp) := an d0 pp0
  have p4 : ratO.le ratR.zero (ratR.add (ratR.add pp pp) (ratR.add pp pp)) := an (an pp0 pp0) (an pp0 pp0)
  have K20 : ratO.le ratR.zero (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) := an a0 p4
  have f4 : ratO.le ratR.zero (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) := an (an o1 o1) (an o1 o1)
  have B0 : ratO.le ratR.zero (ratR.add (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) := an (an K0 K20) f4
  have ep := LatGau.m_pos W E y z hy hz y0 z0 9 0
  obtain ⟨N0, hN0⟩ := TreeExp.t4 (ratR.add (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) (m y z 9 0) B0 ep.1 ep.2
  obtain ⟨N1, hN1⟩ := LatShift.shift_ex (ratR.add (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) i2 B0 hf0 hi
  obtain ⟨n1, hn1⟩ := CutSharp.arch (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add (ratR.add pp s3) pp))
  have hKB : ratO.le (ratR.add (ratR.add (ratR.add pp s3) pp) (cN ratR 4)) (ratR.add (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) := by
    rw [ErrNum.c4e]
    exact of_cert ratR ratO _ _ _ K20 (by lib_ring)
  have hKB1 : ratO.le (ratR.add (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) ratR.one) (ratR.add (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) :=
    of_cert ratR ratO _ _ _ (an K0 (an o1 (an o1 o1))) (by lib_ring)
  have hKB2 := ratO.le_trans _ _ _ (of_cert ratR ratO (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) (ratR.add (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) ratR.one) _ o1 (by lib_ring)) hKB1
  have dB : ratO.le (ratR.add pp s3) (ratR.add (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) := of_cert ratR ratO _ _ _ (an pp0 (an K20 f4)) (by lib_ring)
  have ppB : ratO.le (ratR.add pp pp) (ratR.add (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) := of_cert ratR ratO _ _ _ (an s0 (an K20 f4)) (by lib_ring)
  have pB : ratO.le pp (ratR.add (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ pp0 (by lib_ring)) ppB
  have d0' : ratO.le ratR.zero (ratR.add (ratR.add a (ratR.add pp pp)) ratR.one) := an (an a0 (an pp0 pp0)) o1
  have dB' : ratO.le (ratR.add (ratR.add a (ratR.add pp pp)) ratR.one) (ratR.add (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (an pp0 pp0) (by lib_ring)) hKB1
  have g4 : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i (j + 1)) q4)) (ratR.add (ratR.add pp s3) pp) := by
    rw [e4]
    exact of_cert ratR ratO _ _ _ s0 (by lib_ring)
  have g42 : ratO.le (ratR.mul (lam io M) (ratR.mul (nP (i + 1) (j + 1)) q4)) (ratR.add (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) ratR.one) := by
    rw [e42]
    exact of_cert ratR ratO _ _ _ (an a0 o1) (by lib_ring)
  have hS : ratO.le (cN ratR (W ^ 3)) (ratR.add (ratR.add pp s3) pp) := by
    rw [hs3]
    exact of_cert ratR ratO _ _ _ (an pp0 pp0) (by lib_ring)
  have hK2 : ratO.le (ratR.mul (cN ratR (M + 1)) (cN ratR (T2.b + S2.b))) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) := of_cert ratR ratO _ _ _ (an (sb hac) p4) (by
    generalize ratR.mul (cN ratR (M + 1)) (cN ratR (T2.b + S2.b)) = x
    lib_ring)
  have cb1 := LatShift.cbd W y z hy y0 z0 z1 yb (T.b + S.b) M hc hM
  have cb2 := LatShift.cbd W y z hy y0 z0 z1 yb (T2.b + S2.b) M (by
    have k := mm _ _ _ _ (cn _) y0 hc2 (ratO.le_refl y)
    rw [hy] at k
    exact k) hM
  generalize ratR.add (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) = B at B0 hN0 hN1 hKB hKB1 hKB2 dB pB ppB dB'
  -- the order
  refine ⟨(400 * (t * n) + 1) + (n1 + (N0 + N1)), fun mm' hm => ?_⟩
  obtain ⟨k, ek⟩ := BasePlain.le_ex ((400 * (t * n) + 1) + (n1 + (N0 + N1))) (od mm') (by
    refine Nat.le_trans hm ?_
    show mm' ≤ 2 * mm' + 2
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul mm').symm) (Nat.le_trans (Nat.mul_le_mul (by decide) (Nat.le_refl mm')) (Nat.le_add_right _ _)))
  have oe : od mm' = (n1 + (N0 + N1) + k) + (400 * (t * n) + 1) := by
    rw [ek]
    generalize 400 * (t * n) + 1 = x
    lib_nat
  have T4N : T4 B (m y z 9 0) ((n1 + (N0 + N1) + k) + (400 * (t * n) + 1)) := by
    have u := hN0 (n1 + N1 + k + (400 * (t * n) + 1))
    rw [show N0 + (n1 + N1 + k + (400 * (t * n) + 1)) = (n1 + (N0 + N1) + k) + (400 * (t * n) + 1) by
      generalize 400 * (t * n) + 1 = x
      lib_nat] at u
    exact u
  have sh := hN1 (n1 + N0 + k + (400 * (t * n) + 1))
  rw [show N1 + (n1 + N0 + k + (400 * (t * n) + 1)) = (n1 + (N0 + N1) + k) + (400 * (t * n) + 1) by
    generalize 400 * (t * n) + 1 = x
    lib_nat] at sh
  have hn0 : ratO.le (ratR.add (ratR.add (ratR.add pp s3) pp) (ratR.add (ratR.add pp s3) pp)) (cN ratR ((n1 + (N0 + N1) + k) + 1)) :=
    ratO.le_trans _ _ _ hn1 (RatPick.cmo (Nat.le_trans (Nat.le_trans (Nat.le_add_right n1 (N0 + N1)) (Nat.le_add_right _ k)) (Nat.le_succ _)))
  obtain ⟨D1, pf1⟩ := LinkNum.pf S σ hσ (lam io M) mm'
  obtain ⟨D2, pf2⟩ := LinkNum.pf S2 σ hσ (lam io M) mm'
  generalize n1 + (N0 + N1) + k = n0 at oe T4N sh hn0
  rw [oe] at pf1 pf2
  -- the weights on the group
  obtain ⟨wq, lq, wp, w1, hinv, hx⟩ := ChiExp.oneX (D1 + (D2 + ((E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + de 4 (n0 + (400 * (t * n) + 1) + 1)) + E ^ 12 * W ^ 4 * (400 * (t * n)))))
  have z1' := pf1 _ wq lq (Nat.le_add_right _ _) hx hinv w1
  have z2' := pf2 _ wq lq (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) hx hinv w1
  have dk := Nat.le_trans (Nat.le_trans (Nat.le_add_right (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + de 4 (n0 + (400 * (t * n) + 1) + 1)) (E ^ 12 * W ^ 4 * (400 * (t * n)))) (Nat.le_add_left _ D2)) (Nat.le_add_left _ D1)
  have dl := Nat.le_trans (Nat.le_trans (Nat.le_add_left (E ^ 12 * W ^ 4 * (400 * (t * n))) (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + de 4 (n0 + (400 * (t * n) + 1) + 1))) (Nat.le_add_left _ D2)) (Nat.le_add_left _ D1)
  generalize D1 + (D2 + ((E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + de 4 (n0 + (400 * (t * n) + 1) + 1)) + E ^ 12 * W ^ 4 * (400 * (t * n)))) = Dq at hinv hx dk dl
  obtain ⟨G, G2, r, h, S1, R1, D, er, eq1, eG, eh, eg2, s1, hR1, hG, hD, _, er0, er2, fin⟩ := LatGau.lat S S2 wq lq Dq wp w1 hinv hx W E t n y z hy hz y0 z0 z1 yb hW h1 h2 t1 ht hn hb b1 hb2 io i0 R R0 hR M hM hM2 lo hl hP hP2 hc hc2
    B B0 n0 T4N (ratR.add (ratR.add pp s3) pp) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) (ratR.add (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) ratR.one) g4 hS hKB hn0 hK2 hKB2 (ratO.le_refl _) g42
    nt ns qt qs hqt hqs L hN hNs hc1 hc2' hc10 hc20 p g nh hH hT hnn c c0 hcc hCm k0 C0 hn2 hE p1 q1 hp1 hq1 hpq dk dl dln
  -- the lengths
  have G1 : ratO.le ratR.one (cN ratR G) := RatPick.one_c (by
    rw [eG]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 48) (WidNum.pos W W1 2)) (Nat.succ_le_succ (Nat.zero_le (r + 1)))) (Nat.le_add_left _ _))
  have eg : cN ratR G2 = ratR.mul (cN ratR G) (cN ratR (W ^ 9)) := by
    have a1 := WidNum.k_in W E y z hy hz
    have a2 := WidNum.w_pw W y z hy 11
    have a3 : ratR.mul (m y z 242 4) (m y z 11 0) = m y z 253 4 := m_mul y z 242 4 11 0
    have a4 : G = 144 * (W ^ 2 * (r + 2)) := by
      rw [eG]
      generalize W ^ 2 = x
      generalize r + 2 = x'
      lib_nat
    have a5 : ratR.mul (m y z 242 4) (cN ratR (E ^ 4 * W ^ 13)) = cN ratR (W ^ 11) := by
      refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (W ^ 11)) (m y z 11 0)) (ratR.mul (m y z 242 4) (cN ratR (E ^ 4 * W ^ 13)))) (by rw [a2, ratR.one_mul]) ?_
      refine Eq.trans (b := ratR.mul (cN ratR (W ^ 11)) (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (ratR.mul (m y z 242 4) (m y z 11 0)))) ?_ (by
        rw [a3, a1, ratR.mul_comm, ratR.one_mul])
      generalize cN ratR (W ^ 11) = x1
      generalize cN ratR (E ^ 4 * W ^ 13) = x2
      generalize m y z 242 4 = x3
      generalize m y z 11 0 = x4
      lib_ring
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR G2) h) (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (cN ratR (r + 2)))) ?_ ?_
    · refine Eq.trans (b := ratR.mul (cN ratR G2) (ratR.mul (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (cN ratR (r + 2))) h)) (by rw [eh, ratR.mul_comm, ratR.one_mul]) ?_
      generalize cN ratR G2 = x1
      generalize cN ratR (E ^ 4 * W ^ 13) = x2
      generalize cN ratR (r + 2) = x3
      lib_ring
    · rw [eg2, a4, cm 144 (W ^ 2 * (r + 2)), cm (W ^ 2) (r + 2)]
      refine Eq.trans (b := ratR.mul (cN ratR 144) (ratR.mul (ratR.mul (m y z 242 4) (cN ratR (E ^ 4 * W ^ 13))) (cN ratR (r + 2)))) ?_ ?_
      · generalize cN ratR 144 = x1
        generalize cN ratR (E ^ 4 * W ^ 13) = x2
        generalize cN ratR (r + 2) = x3
        generalize m y z 242 4 = x4
        lib_ring
      · rw [a5, show W ^ 11 = W ^ 2 * W ^ 9 from WidNum.pwa W 2 9, cm]
        generalize cN ratR 144 = x1
        generalize cN ratR (W ^ 2) = x2
        generalize cN ratR (r + 2) = x3
        generalize cN ratR (W ^ 9) = x4
        lib_ring
  have w27 : cN ratR (W ^ 27) = ratR.mul (cN ratR (W ^ 9)) (ratR.mul (cN ratR (W ^ 9)) (cN ratR (W ^ 9))) := by
    rw [show W ^ 27 = W ^ 9 * W ^ 18 from WidNum.pwa W 9 18, show W ^ 18 = W ^ 9 * W ^ 9 from WidNum.pwa W 9 9, cm, cm]
  have hA := LatShift.ua (cN ratR G) (cN ratR (W ^ 9)) (Kd p T2.v (m y z 223 4) c) (Ka p (m y z 223 4)) (ratR.add Kc (m y z 223 4)) (cN ratR G2) G1 eg
  rw [← w27] at hA
  have Vp : Pos ratR ratO (ck wq lq (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13))) := LatShift.pos_r _ _ (cn _) (ConNum.ck_lo wq lq Dq w1 hx (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13)) (Nat.le_trans (Nat.le_add_right _ _) dk))
  have Sp : Pos ratR ratO S1 := LatShift.pos_r _ _ (an o1 o1) s1
  have kk0 : ratO.le ratR.zero (ratR.add Kc (m y z 223 4)) := an PivRan.kc_nn (q 223 4)
  have F20 : ratO.le ratR.zero (I ratR (wn wq S2.b) (ln lq S2.b) (fw S2 (n0 + (400 * (t * n) + 1)) (lam io M) (ratR.add (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) ratR.one))) :=
    GridAve.I_nn _ _ (LinkInv.wn_nn wq wp S2.b) _ (fun y _ => CellLat.fw0 S2 io i0 M (n0 + 400 * (t * n)) _ g42 y)
  have F10 : ratO.le ratR.zero (I ratR (wn wq S.b) (ln lq S.b) (fw S (n0 + (400 * (t * n) + 1)) (lam io M) (ratR.add (ratR.add pp s3) pp))) :=
    GridAve.I_nn _ _ (LinkInv.wn_nn wq wp S.b) _ (fun y _ => CellLat.fw0 S io i0 M (n0 + 400 * (t * n)) _ g4 y)
  have cp0 := TreeExp.cp_nn (m y z 9 0) (q 9 0) ((T2.b + S2.b) * (M + 1) + 1)
  have cp2 := LatExp.cp_b (m y z 9 0) (q 9 0) _ cb2
  have q0 := ActUp.qa_nn (ε := m y z 9 0) (M := M) (N := n0 + 400 * (t * n)) (q 9 0) (T.b + S.b) (ratR.add (ratR.add (ratR.add pp s3) pp) er) ratR.one (an K0 er0) o1
  have A0 : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR G2) (cN ratR G2)) (ratR.add Kc (m y z 223 4)))) (ratR.mul (ratR.mul (Kd p T2.v (m y z 223 4) c) (ratR.add (Kd p T2.v (m y z 223 4) c) (Ka p (m y z 223 4)))) (ratR.add Kc (m y z 223 4)))) (cN ratR G2)) :=
    mn (mn (mn (an o1 o1) (mn (mn (cn _) (cn _)) kk0)) (mn (mn C0 (an C0 k0)) kk0)) (cn _)
  have U0 : ratO.le ratR.zero (LatShift.Uu W (Kd p T2.v (m y z 223 4) c) (Ka p (m y z 223 4)) (ratR.add Kc (m y z 223 4))) := an o1 (mn (mn (cn _) (an o1 o1)) (mn (mn C0 (an C0 k0)) (mn kk0 kk0)))
  have al := LatPow.alg _ _ R1 D _ _ _ S1 _ _ (cN ratR G) _ _ (LatShift.Uu W (Kd p T2.v (m y z 223 4) c) (Ka p (m y z 223 4)) (ratR.add Kc (m y z 223 4))) S.b S2.b (LatExp.b_two S S2) Vp Sp (HomPos.pos_ge _ G1) hR1 F20 cp0 q0 (an o1 A0) hG hD hA fin
  -- the constants in the exponents
  have qb := LatExp.q_b (m y z 9 0) (q 9 0) (T.b + S.b) M (n0 + 400 * (t * n)) cb1 (ratR.add pp s3) pp er d0 pp0 er0 er2
  have o9 : ratO.le (ratR.add (m y z 9 0) (m y z 9 0)) ratR.one := by
    have k := ErrNum.pay y z y0 z0 yb 2 (by decide) 8 0
    have k' := mono y z y0 z0 z1 (ErrNum.y4 y y0 yb) 0 0 8 0
    have o00 : m y z 0 0 = ratR.one := by
      show ratR.mul ratR.one ratR.one = ratR.one
      lib_ring
    rw [o00] at k'
    change ratO.le (ratR.mul (cN ratR 2) (m y z 9 0)) (m y z 8 0) at k
    rw [StpPick.c2e] at k
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ k k')
    generalize m y z 9 0 = x
    lib_ring
  have mb := LatExp.m_b B (m y z 9 0) (q 9 0) o9 (n0 + (400 * (t * n) + 1)) T4N pp (ratR.add (ratR.add a (ratR.add pp pp)) ratR.one) (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) pp0 d0' K20 (by lib_ring) hKB1
  obtain ⟨sh1, sh1'⟩ := (LatShift.shift S wq lq wp B (n0 + (400 * (t * n) + 1)) (lam io M) (ratR.add pp s3) (ratR.add (ratR.add pp s3) pp) l0 d0 dB sh (by
    rw [hpp]
    exact pB) (by rw [hpp]) g4)
  have sh2 := (LatShift.shift S2 wq lq wp B (n0 + (400 * (t * n) + 1)) (lam io M) (ratR.add (ratR.add a (ratR.add pp pp)) ratR.one) (ratR.add (ratR.add a (ratR.add (ratR.add pp pp) (ratR.add pp pp))) ratR.one) l0 d0' dB' sh (by
    rw [e2p]
    exact ppB) (by
    rw [e2p]
    lib_ring) g42).2
  rw [← z1'] at sh1 sh1'
  rw [← z2'] at sh2
  have N1' := fun x x0 => LatExp.ex_1 (n0 + (400 * (t * n) + 1)) x x0
  have zpos : ∀ (F Z e : Q), ratO.le ratR.zero F → ratO.le ratR.one e → ratO.le F (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul e Z)) → ratO.le ratR.zero Z := fun F Z e hF he h => by
    have p2 : Pos ratR ratO (ratR.add ratR.one ratR.one) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ o1 (by lib_ring))
    refine LatPow.cnl (ratR.mul (ratR.add ratR.one ratR.one) e) _ _ (LatPow.pp_mul _ _ p2 (HomPos.pos_ge _ he)) (ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ hF h)) (R2aAbs.leq ratR ratO _ _ ?_))
    · lib_ring
    · lib_ring
  have Zp1 := zpos _ _ _ F10 (N1' _ d0) sh1'
  have Zp2 := zpos _ _ _ F20 (N1' _ d0') sh2
  have fi := LatExp.fin _ _ _ _ _ (ex (n0 + (400 * (t * n) + 1)) pp) _ _ _ _ _ _ _ _ (HomPos.pos_ge _ (N1' _ d0)) (HomPos.pos_ge _ (N1' _ K20)) Zp1 Zp2 F10 (ex_nn _ _ pp0) (ex_nn _ _ d0') (mn k0 k0) (TwistGap.sq0 ratR ratO _) (mn U0 cp0) q0
    (mn (an o1 o1) (mn LatExp.s16_0 LatExp.s16_0)) sh1 sh2 qb mb al
  refine ratO.le_trans _ _ _ fi ?_
  have Kt0 : ratO.le ratR.zero LatShift.Kt := by
    have t0 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := an o1 o1
    have s0 := LatExp.s16_0
    exact mn (mn t0 (mn t0 (mn t0 (mn t0 t0)))) (mn (mn (mn t0 t0) t0) (mn (mn (mn t0 (mn s0 s0)) (mn t0 (mn s0 s0))) (mn (mn t0 t0) s0)))
  refine mm _ _ _ _ (mn Kt0 (mn (TwistGap.sq0 ratR ratO _) (mn U0 cp0))) Zp2 ?_ (ratO.le_refl _)
  exact mm _ _ _ _ Kt0 (mn (TwistGap.sq0 ratR ratO _) (mn U0 (an o1 o1))) (ratO.le_refl _) (mm _ _ _ _ (TwistGap.sq0 ratR ratO _) (mn U0 (an o1 o1)) (ratO.le_refl _) (mm _ _ _ _ U0 (an o1 o1) (ratO.le_refl _) cp2))
end

end LatLoss
#print axioms LatLoss.loss
