/-
  ym/NearLam — T45, CL1-b3 (Band0, region of BandP, step 47m-15fn): **the partition function at two close couplings**.
  In ym/LatLoss the coupling is λ = (M + 1) / R² with R rational, which is not every rational number.
    ex_near   the truncated exponentials of K − λ A and K − λ' A differ by a factor ≤ 16 if λ' ≤ λ and (λ − λ') A ≤ 2
    near      **so Z(λ) ≤ 64 Z(λ') and Z(λ') ≤ 64 Z(λ) at all large orders** if (λ − λ') 4 nP ≤ 1
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatShift

namespace NearLam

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
open UVRec (of_cert)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)
open PeakSum (cn)
open YMChain (Pos)
open BoxTurn (Ad)
open GSeq (zn od)
open TwistBox (St)
open LatExp (s16)

theorem t0 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := an o1 o1

/-- **one configuration** -/
theorem ex_near (N : Nat) (K l l' A : Q) (A0 : ratO.le ratR.zero A) (h : ratO.le l' l) (k0 : ratO.le ratR.zero (ratR.add K (ratR.neg (ratR.mul l A)))) (hd : ratO.le (ratR.mul (ratR.add l (ratR.neg l')) A) (ratR.add ratR.one ratR.one)) :
    ratO.le (ex N (ratR.add K (ratR.neg (ratR.mul l A)))) (ex N (ratR.add K (ratR.neg (ratR.mul l' A)))) ∧ ratO.le (ex N (ratR.add K (ratR.neg (ratR.mul l' A)))) (ratR.mul s16 (ex N (ratR.add K (ratR.neg (ratR.mul l A))))) := by
  have m := mn (sb h) A0
  constructor
  · exact TrunStep.ex_mo N _ _ k0 (of_cert ratR ratO _ _ _ m (by lib_ring))
  · have e : ratR.add K (ratR.neg (ratR.mul l' A)) = ratR.add (ratR.add K (ratR.neg (ratR.mul l A))) (ratR.mul (ratR.add l (ratR.neg l')) A) := by lib_ring
    rw [e]
    refine ratO.le_trans _ _ _ (TrunStep.ex_mo N _ _ (an k0 m) (of_cert ratR ratO _ (ratR.add (ratR.add K (ratR.neg (ratR.mul l A))) (ratR.add ratR.one ratR.one)) _ (sb hd) (by lib_ring))) ?_
    refine ratO.le_trans _ _ _ (TrunStep.ex_low N _ _ k0 t0) ?_
    have x := ex_nn N _ k0
    refine of_cert ratR ratO _ _ _ (mn x (sb (LatExp.ex2 N))) ?_
    generalize ex N (ratR.add ratR.one ratR.one) = p
    generalize s16 = q
    generalize ex N (ratR.add K (ratR.neg (ratR.mul l A))) = r
    lib_ring

/-- the number 64 -/
def s64 : Q := ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) s16

theorem s64_0 : ratO.le ratR.zero s64 := mn (mn t0 t0) LatExp.s16_0

/-- the algebra of the comparison -/
theorem alg (Z Z' F F' e e' s : Q) (e0 : Pos ratR ratO e) (e0' : Pos ratR ratO e') (z0 : ratO.le ratR.zero Z) (z0' : ratO.le ratR.zero Z') (s0 : ratO.le ratR.zero s)
    (a1 : ratO.le (ratR.mul e Z) (ratR.mul (ratR.add ratR.one ratR.one) F)) (a2 : ratO.le F (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul e Z)))
    (b1 : ratO.le (ratR.mul e' Z') (ratR.mul (ratR.add ratR.one ratR.one) F')) (b2 : ratO.le F' (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul e' Z')))
    (f1 : ratO.le F F') (f2 : ratO.le F' (ratR.mul s F)) (g1 : ratO.le e e') (g2 : ratO.le e' (ratR.mul s e)) :
    ratO.le Z (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) s) Z') ∧ ratO.le Z' (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) s) Z) := by
  constructor
  · refine LatPow.cnl e _ _ e0 (of_cert ratR ratO _ _ _ (an (an (sb a1) (mn t0 (sb f1))) (an (mn t0 (sb b2)) (mn (mn (mn t0 t0) z0') (sb g2)))) ?_)
    lib_ring
  · refine LatPow.cnl e' _ _ e0' (of_cert ratR ratO _ _ _ (an (an (sb b1) (mn t0 (sb f2))) (an (mn (mn t0 s0) (sb a2)) (mn (mn (mn (mn t0 t0) s0) z0) (sb g1)))) ?_)
    lib_ring

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

set_option maxHeartbeats 4000000 in
include S in
/-- **the partition functions at two close couplings** -/
theorem near (σ : St → Nat × Nat → Q) (hσ : ∀ z p, σ z p = ratR.one) (l l' : Q) (l0' : ratO.le ratR.zero l') (h : ratO.le l' l) (hd : ratO.le (ratR.mul (ratR.add l (ratR.neg l')) (ratR.mul (nP i j) q4)) ratR.one) :
    ∃ m0, ∀ m, m0 ≤ m → ratO.le (zn (SiteNum.dm i j) σ (ratR.add l l) m) (ratR.mul s64 (zn (SiteNum.dm i j) σ (ratR.add l' l') m)) ∧ ratO.le (zn (SiteNum.dm i j) σ (ratR.add l' l') m) (ratR.mul s64 (zn (SiteNum.dm i j) σ (ratR.add l l) m)) := by
  have l0 := ratO.le_trans _ _ _ l0' h
  have P0 : ratO.le ratR.zero (nP i j) := cn _
  obtain ⟨hf, hf0⟩ := RatPick.inv 2 (by decide)
  rw [StpPick.c2e] at hf hf0
  generalize LibRat.invQ (ratR.add ratR.one ratR.one) = i2 at hf hf0
  have hi : ratR.add i2 i2 = ratR.one := by
    rw [← hf]
    lib_ring
  have p0 := mn l0 (an P0 P0)
  have p0' := mn l0' (an P0 P0)
  have q0 := mn (sb h) (an P0 P0)
  have e4 : ratR.mul l (ratR.mul (nP i j) q4) = ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul l (ratR.add (nP i j) (nP i j))) := by
    unfold BoxLow.q4
    generalize nP i j = P
    lib_ring
  have B0 : ratO.le ratR.zero (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul l (ratR.add (nP i j) (nP i j)))) := an p0 p0
  obtain ⟨N1, hN1⟩ := LatShift.shift_ex _ i2 B0 hf0 hi
  refine ⟨N1, fun m hm => ?_⟩
  obtain ⟨k, ek⟩ := BasePlain.le_ex N1 (od m) (by
    refine Nat.le_trans hm ?_
    show m ≤ 2 * m + 2
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul m).symm) (Nat.le_trans (Nat.mul_le_mul (by decide) (Nat.le_refl m)) (Nat.le_add_right _ _)))
  have sh := hN1 k
  rw [← ek] at sh
  obtain ⟨D1, pf1⟩ := LinkNum.pf S σ hσ l m
  obtain ⟨D2, pf2⟩ := LinkNum.pf S σ hσ l' m
  obtain ⟨wq, lq, wp, w1, hinv, hx⟩ := ChiExp.oneX (D1 + D2)
  have z1 := pf1 _ wq lq (Nat.le_add_right _ _) hx hinv w1
  have z2 := pf2 _ wq lq (Nat.le_add_left _ _) hx hinv w1
  have g4 := R2aAbs.leq ratR ratO _ _ e4
  have g4' : ratO.le (ratR.mul l' (ratR.mul (nP i j) q4)) (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul l (ratR.add (nP i j) (nP i j)))) := by
    rw [← e4]
    exact mm _ _ _ _ l0' (mn P0 (an (an o1 o1) (an o1 o1))) h (ratO.le_refl _)
  -- the second constant: d' = 2 l (2 P) − l' (2 P)
  have d0' : ratO.le ratR.zero (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul (ratR.add l (ratR.neg l')) (ratR.add (nP i j) (nP i j)))) := an p0 q0
  have s1 := LatShift.shift S wq lq wp _ (od m) l (ratR.mul l (ratR.add (nP i j) (nP i j))) _ l0 p0 (of_cert ratR ratO _ _ _ p0 (by
    generalize nP i j = P
    lib_ring)) sh (of_cert ratR ratO _ _ _ p0 (by
    generalize nP i j = P
    lib_ring)) rfl g4
  have s2 := LatShift.shift S wq lq wp _ (od m) l' (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul (ratR.add l (ratR.neg l')) (ratR.add (nP i j) (nP i j)))) (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul l (ratR.add (nP i j) (nP i j)))) l0' d0' (of_cert ratR ratO _ _ _ p0' (by
    generalize nP i j = P
    lib_ring)) sh (of_cert ratR ratO _ _ _ (an p0 q0) (by
    generalize nP i j = P
    lib_ring)) (by
    generalize nP i j = P
    lib_ring) g4'
  rw [← z1] at s1
  rw [← z2] at s2
  have n := LinkInv.wn_nn wq wp S.b
  have key : ∀ y : Cf ratR S.b, ratO.le (fw S (od m) l (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul l (ratR.add (nP i j) (nP i j)))) y) (fw S (od m) l' (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul l (ratR.add (nP i j) (nP i j)))) y) ∧
      ratO.le (fw S (od m) l' (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul l (ratR.add (nP i j) (nP i j)))) y) (ratR.mul s16 (fw S (od m) l (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul l (ratR.add (nP i j) (nP i j)))) y)) := fun y => by
    have a0 := LatWt.ad_0 _ (GridCfg.yc_u S y)
    have a1 := CellGrid.ad_t _ (GridCfg.yc_u S y)
    refine ex_near (od m) _ l l' (Ad i j (yc S y)) a0 h ?_ ?_
    · rw [← e4]
      refine of_cert ratR ratO _ _ _ (mn l0 (sb a1)) ?_
      generalize Ad i j (yc S y) = x
      generalize ratR.mul (nP i j) q4 = P
      lib_ring
    · refine ratO.le_trans _ _ _ (mm _ _ _ _ (sb h) (ratO.le_trans _ _ _ a0 a1) (ratO.le_refl _) a1) (ratO.le_trans _ _ _ hd (of_cert ratR ratO _ _ _ o1 (by lib_ring)))
  have f1 := GridAve.I_mo (wn wq S.b) (ln lq S.b) n _ _ (fun y _ => (key y).1)
  have f2 := GridAve.I_mo (wn wq S.b) (ln lq S.b) n _ _ (fun y _ => (key y).2)
  rw [GridAve.I_ml] at f2
  have F0 : ratO.le ratR.zero (I ratR (wn wq S.b) (ln lq S.b) (fw S (od m) l (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.mul l (ratR.add (nP i j) (nP i j)))))) := GridAve.I_nn _ _ n _ (fun y _ => by
    refine ex_nn (od m) _ ?_
    rw [← e4]
    refine of_cert ratR ratO _ _ _ (mn l0 (sb (CellGrid.ad_t _ (GridCfg.yc_u S y)))) ?_
    generalize Ad i j (yc S y) = x
    generalize ratR.mul (nP i j) q4 = P
    lib_ring)
  have e1 := LatExp.ex_1 (od m) _ p0
  have e2 := LatExp.ex_1 (od m) _ d0'
  have p2 : Pos ratR ratO (ratR.add ratR.one ratR.one) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ o1 (by lib_ring))
  have zpos : ∀ (F Z e : Q), ratO.le ratR.zero F → ratO.le ratR.one e → ratO.le F (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul e Z)) → ratO.le ratR.zero Z := fun F Z e hF he h => by
    refine LatPow.cnl (ratR.mul (ratR.add ratR.one ratR.one) e) _ _ (LatPow.pp_mul _ _ p2 (HomPos.pos_ge _ he)) (ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ hF h)) (R2aAbs.leq ratR ratO _ _ ?_))
    · lib_ring
    · lib_ring
  have Z0 := zpos _ _ _ F0 e1 s1.2
  have Z0' := zpos _ _ _ (ratO.le_trans _ _ _ F0 f1) e2 s2.2
  refine alg _ _ _ _ _ _ s16 (HomPos.pos_ge _ e1) (HomPos.pos_ge _ e2) Z0 Z0' LatExp.s16_0 s1.1 s1.2 s2.1 s2.2 f1 f2 (TrunStep.ex_mo _ _ _ p0 (of_cert ratR ratO _ _ _ q0 (by
    generalize ratR.mul l (ratR.add (nP i j) (nP i j)) = u
    lib_ring))) ?_
  refine ratO.le_trans _ _ _ (TrunStep.ex_mo _ _ (ratR.add (ratR.mul l (ratR.add (nP i j) (nP i j))) (ratR.add ratR.one ratR.one)) d0' ?_) (ratO.le_trans _ _ _ (TrunStep.ex_low _ _ _ p0 t0) ?_)
  · refine of_cert ratR ratO _ _ _ (an (sb hd) (an q0 o1)) ?_
    unfold BoxLow.q4
    generalize nP i j = P
    lib_ring
  · refine of_cert ratR ratO _ _ _ (mn (ratO.le_trans _ _ _ o1 e1) (sb (LatExp.ex2 (od m)))) ?_
    generalize ex (od m) (ratR.add ratR.one ratR.one) = p
    generalize s16 = q
    generalize ex (od m) (ratR.mul l (ratR.add (nP i j) (nP i j))) = r
    lib_ring
end

end NearLam
#print axioms NearLam.t0
#print axioms NearLam.ex_near
#print axioms NearLam.s64_0
#print axioms NearLam.alg
#print axioms NearLam.near
