/-
  ym/LatShift — T45, CL1-b3 (Band0, region of BandP, step 47m-15fm): **a constant in the exponent, for the partition function**.
    shift_ex   a constant in the exponent, up to a factor 2 on both sides
    shift      the same for the partition function: ex(d) Z ≤ 2 F and F ≤ 2 ex(d) Z
    cbd        the error factors are at most 2
    ua         1 + A ≤ G³ U for the factor A of the two determinants
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatGau
import ym.LatExp
import ym.CutSharp
import ym.ExpShift

namespace LatShift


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

theorem pos_r (c x : Q) (c0 : ratO.le ratR.zero c) (h : ratO.le ratR.one (ratR.mul c x)) : Pos ratR ratO x := by
  refine ⟨?_, fun e => ?_⟩
  · cases ratO.le_total ratR.zero x with
    | inl a => exact a
    | inr a =>
      have k := ratO.le_trans _ _ _ h (of_cert ratR ratO (ratR.mul c x) ratR.zero _ (mn c0 (sb a)) (by lib_ring))
      exact absurd (ratO.le_antisymm _ _ k o1) HaarGenS.one_ne
  · rw [e] at h
    exact HaarGenS.one_ne (ratO.le_antisymm _ _ (ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ (by lib_ring))) o1)

/-- **a constant in the exponent** -/
theorem shift_ex (B i2 : Q) (B0 : ratO.le ratR.zero B) (i0 : ratO.le ratR.zero i2) (hi : ratR.add i2 i2 = ratR.one) : ∃ N0, ∀ j A d, ab ratR ratO A B → ab ratR ratO d B → ratO.le ratR.zero (ratR.add A d) →
    ratO.le (ratR.mul (ex (N0 + j) d) (ex (N0 + j) A)) (ratR.mul (ratR.add ratR.one ratR.one) (ex (N0 + j) (ratR.add A d))) ∧ ratO.le (ex (N0 + j) (ratR.add A d)) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ex (N0 + j) d)) (ex (N0 + j) A)) := by
  have n0 : i2 ≠ ratR.zero := fun e => HaarGenS.one_ne (by
    rw [← hi, e]
    lib_ring)
  obtain ⟨N0, h⟩ := ExpShift.pair B i2 B0 i0 n0
  refine ⟨N0, fun j A d hA hd hn => ?_⟩
  obtain ⟨a, b⟩ := h j A d hA hd
  have g := ActLim.ex_one_le _ hn (N0 + j)
  generalize ex (N0 + j) (ratR.add A d) = u at a b g ⊢
  generalize ex (N0 + j) A = v at a b ⊢
  generalize ex (N0 + j) d = w at a b ⊢
  have iu := mn i0 (sb g)
  constructor
  · refine of_cert ratR ratO _ _ _ (an (sb a) (an (sb g) i0)) ?_
    refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) u) (ratR.neg (ratR.mul w v))) (ratR.add (ratR.add i2 i2) (ratR.neg ratR.one))) (by
      rw [hi]
      lib_ring) (by lib_ring)
  · refine of_cert ratR ratO _ _ _ (an (an (sb b) (sb b)) (an iu iu)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) w) v) (ratR.neg (ratR.add (ratR.add u u) (ratR.neg (ratR.mul (ratR.add i2 i2) u))))) (by
      rw [hi]
      lib_ring) (by lib_ring)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- **the partition function with a constant in the exponent** -/
theorem shift (w : Un ratR → Q) (l : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w u)) (B : Q) (N : Nat) (lm d K : Q) (l0 : ratO.le ratR.zero lm) (d0 : ratO.le ratR.zero d) (dB : ratO.le d B)
    (h : ∀ A d, ab ratR ratO A B → ab ratR ratO d B → ratO.le ratR.zero (ratR.add A d) →
      ratO.le (ratR.mul (ex N d) (ex N A)) (ratR.mul (ratR.add ratR.one ratR.one) (ex N (ratR.add A d))) ∧ ratO.le (ex N (ratR.add A d)) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ex N d)) (ex N A)))
    (hB : ratO.le (ratR.mul lm (ratR.add (nP i j) (nP i j))) B) (hK : ratR.add d (ratR.mul lm (ratR.add (nP i j) (nP i j))) = K) (h4 : ratO.le (ratR.mul lm (ratR.mul (nP i j) q4)) K) :
    ratO.le (ratR.mul (ex N d) (I ratR (wn w S.b) (ln l S.b) (fw S N lm (ratR.mul lm (ratR.add (nP i j) (nP i j)))))) (ratR.mul (ratR.add ratR.one ratR.one) (I ratR (wn w S.b) (ln l S.b) (fw S N lm K))) ∧
    ratO.le (I ratR (wn w S.b) (ln l S.b) (fw S N lm K)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ex N d) (I ratR (wn w S.b) (ln l S.b) (fw S N lm (ratR.mul lm (ratR.add (nP i j) (nP i j))))))) := by
  have key : ∀ y : Cf ratR S.b, ratO.le (ratR.mul (ex N d) (fw S N lm (ratR.mul lm (ratR.add (nP i j) (nP i j))) y)) (ratR.mul (ratR.add ratR.one ratR.one) (fw S N lm K y)) ∧ ratO.le (fw S N lm K y) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ex N d)) (fw S N lm (ratR.mul lm (ratR.add (nP i j) (nP i j))) y)) := fun y => by
    have a0 := mn l0 (LatWt.ad_0 _ (GridCfg.yc_u S y))
    have a1 := mn l0 (sb (CellGrid.ad_t _ (GridCfg.yc_u S y)))
    have e : ratR.add (ratR.add (ratR.mul lm (ratR.add (nP i j) (nP i j))) (ratR.neg (ratR.mul lm (Ad i j (yc S y))))) d = ratR.add K (ratR.neg (ratR.mul lm (Ad i j (yc S y)))) := by
      rw [← hK]
      generalize Ad i j (yc S y) = x
      generalize nP i j = P
      lib_ring
    unfold GridCfg.fw
    rw [← e]
    refine h _ d ⟨?_, ?_⟩ ⟨dB, ?_⟩ ?_
    · generalize ratR.mul lm (Ad i j (yc S y)) = x at a0 ⊢
      exact ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ a0 (by lib_ring)) hB
    · refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ a1 ?_) hB
      generalize Ad i j (yc S y) = x
      generalize nP i j = P
      unfold BoxLow.q4
      lib_ring
    · exact ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (an d0 d0) (by lib_ring)) dB
    · rw [e]
      refine of_cert ratR ratO _ _ _ (an (sb h4) a1) ?_
      generalize Ad i j (yc S y) = x
      generalize nP i j = P
      lib_ring
  have n := LinkInv.wn_nn w w0 S.b
  refine ⟨?_, ?_⟩
  · rw [← GridAve.I_ml, ← GridAve.I_ml]
    exact GridAve.I_mo _ _ n _ _ (fun y _ => (key y).1)
  · rw [← ratR.mul_assoc, ← GridAve.I_ml]
    exact GridAve.I_mo _ _ n _ _ (fun y _ => (key y).2)
end

/-- **the error factors** -/
theorem cbd (W : Nat) (y z : Q) (hy : ratR.mul (cN ratR W) y = ratR.one) (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one) (yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one) (a M : Nat) (ha : ratO.le (ratR.mul (cN ratR a) y) ratR.one) (hM : M + 1 ≤ W ^ 7) :
    ratO.le (ratR.mul (cN ratR 4) (ratR.mul (cN ratR (a * (M + 1) + 1)) (m y z 9 0))) ratR.one := by
  have q := nn y z y0 z0
  have o00 : m y z 0 0 = ratR.one := by
    show ratR.mul ratR.one ratR.one = ratR.one
    lib_ring
  have o10 : m y z 1 0 = y := by
    show ratR.mul (ratR.mul ratR.one y) ratR.one = y
    lib_ring
  have p := ErrNum.pay y z y0 z0 yb 8 (by decide) 0 0
  change ratO.le (ratR.mul (cN ratR 8) (m y z 1 0)) (m y z 0 0) at p
  rw [o00, o10, show (8 : Nat) = 2 * 4 from rfl, cm, StpPick.c2e] at p
  have w7 := WidNum.w_pw W y z hy 7
  have k7 := mm _ _ _ _ (cn (M + 1)) (q 7 0) (RatPick.cmo hM) (ratO.le_refl (m y z 7 0))
  rw [w7] at k7
  have e9 : m y z 9 0 = ratR.mul (m y z 7 0) (ratR.mul (m y z 1 0) (m y z 1 0)) := by
    rw [m_mul, m_mul]
  rw [o10] at e9
  have y1 := mono y z y0 z0 z1 (ErrNum.y4 y y0 yb) 0 0 1 0
  change ratO.le (m y z 1 0) (m y z 0 0) at y1
  rw [o00, o10] at y1
  have q7 := q 7 0
  have x7 : ratO.le (m y z 7 0) ratR.one := by
    have b := mm _ _ _ _ o1 q7 (RatPick.one_c (Nat.succ_le_succ (Nat.zero_le M))) (ratO.le_refl (m y z 7 0))
    rw [ratR.one_mul] at b
    exact ratO.le_trans _ _ _ b k7
  rw [e9, SU2Char.cN_add ratR (a * (M + 1)) 1, cm, show cN ratR 1 = ratR.one from by decide]
  have f4 := cn 4
  have a0 := cn a
  have b0 := cn (M + 1)
  generalize cN ratR 4 = f at p f4 ⊢
  generalize cN ratR a = A at ha a0 ⊢
  generalize cN ratR (M + 1) = C at k7 b0 ⊢
  generalize m y z 7 0 = x at k7 q7 x7 ⊢
  refine of_cert ratR ratO _ _ _ (an (sb p) (mn (mn f4 y0) (an (an (mn (mn b0 q7) (sb ha)) (sb k7)) (an (mn q7 (sb y1)) (sb x7))))) ?_
  lib_ring

/-- the constant -/
def Kt : Q := ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))))) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul s16 s16)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul s16 s16))) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) s16)))

/-- the factor of the two determinants -/
def Uu (W : Nat) (kd ka kk : Q) : Q := ratR.add ratR.one (ratR.mul (ratR.mul (cN ratR (W ^ 27)) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul kd (ratR.add kd ka)) (ratR.mul kk kk)))

theorem ua (g w kd ka kk G2 : Q) (hg : ratO.le ratR.one g) (e : G2 = ratR.mul g w) :
    ratO.le (ratR.add ratR.one (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul G2 G2) kk)) (ratR.mul (ratR.mul kd (ratR.add kd ka)) kk)) G2))
      (ratR.mul (ratR.mul g (ratR.mul g g)) (ratR.add ratR.one (ratR.mul (ratR.mul (ratR.mul w (ratR.mul w w)) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul kd (ratR.add kd ka)) (ratR.mul kk kk))))) := by
  have g0 := ratO.le_trans _ _ _ o1 hg
  rw [e]
  refine of_cert ratR ratO _ _ _ (an (mn (mn g0 g0) (sb hg)) (an (mn g0 (sb hg)) (sb hg))) ?_
  lib_ring


end LatShift
#print axioms LatShift.pos_r
#print axioms LatShift.shift_ex
#print axioms LatShift.shift
#print axioms LatShift.cbd
#print axioms LatShift.ua
