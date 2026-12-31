/-
  ym/BoxFloor — T45, CL1-b3 (Band0, region of BandP, step 47m-15dq): **the sum of the box is not small**, the hypothesis zl of ym/CellLat.
  At the configurations near 1 at every free link the action is small, and the function of the cell with the base 1 is small at the others, so the mean of the weight is at least
  the weight at a small action times half the mean of that function, which is known exactly.
    nb_p     |ab − 1| ≤ |a − 1| + |b − 1| for unit quaternions
    near_ad  **the action is at most n_P (4 s)² if every link is within s of 1**
    low      ex(K' − a) (V − δ) ≤ Z
    zl       **2 r ≤ |X| Z for the remainder r of ym/CellLat, if 2 ex(K' − S₀) ≤ ex(K' − a) (V − δ)**
  The numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellLat

namespace BoxFloor

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open AxOne hiding ex
open FreeLnk
open GridBox hiding mv
open CurlMove (m1 plq)
open PlaqMove (Nb nb_mul nb_add nb_qc nb_one)
open SliceGp (Un Cf unG cfG)
open SU2Char (cN)
open LinkIntegral (pwR)
open PivGau (Vn JJ)
open PivGrid (J1)
open ExpGain (ex ex_nn)
open ActLow (lam)
open BoxLow (nP q4)
open BoxTurn (Ad df1)
open TorCurl (n2 tt)
open GridCfg (yc fw pts)
open BasePlain (bs y0)
open BmpMean (gf)
open BoxAt (u1 tB')
open GaussSum (sm)
open CubeMono (I)
open PolyInv (Ri Li)
open LinkInv (Pd wn ln)

theorem o1 : ratO.le ratR.zero ratR.one := RootLow.o1

theorem m1_mul (a b : H4 Q) : m1 ratR (qm ratR a b) = qa ratR (qm ratR (m1 ratR a) b) (m1 ratR b) := by
  cases a with | mk a0 a =>
  cases a
  cases b with | mk b0 b =>
  cases b
  apply h4_ext <;> (dsimp only [m1, qm, qa, qg, qo, TwistGap.dot, TwistGap.cr, TwistGap.sc, TwistGap.ad, TwistGap.ng]; try lib_ring)
theorem m1_qc (a : H4 Q) : m1 ratR (qc ratR a) = qc ratR (m1 ratR a) := by
  cases a with | mk a0 a =>
  cases a
  apply h4_ext <;> (dsimp only [m1, qc, qa, qg, qo, TwistGap.ad, TwistGap.ng]; try lib_ring)

/-- **the distance of a product from 1** -/
theorem nb_p (a b : H4 Q) (ub : TwistGap.qn ratR b = ratR.one) (s t : Q) (h : Nb ratR ratO (m1 ratR a) s) (h' : Nb ratR ratO (m1 ratR b) t) : Nb ratR ratO (m1 ratR (qm ratR a b)) (ratR.add s t) := by
  have k := nb_mul ratR ratO (m1 ratR a) b s ratR.one h (nb_one ratR ratO o1 b ub)
  rw [ratR.mul_comm, ratR.one_mul] at k
  rw [m1_mul]
  exact nb_add ratR ratO PolyLoss.rtQ _ _ s t k h'
theorem nb_c (a : H4 Q) (s : Q) (h : Nb ratR ratO (m1 ratR a) s) : Nb ratR ratO (m1 ratR (qc ratR a)) s := by
  rw [m1_qc]
  exact nb_qc ratR ratO _ _ h

/-- 4 s -/
def s4 (s : Q) : Q := ratR.add (ratR.add (ratR.add s s) s) s

theorem plq_n {A : Type} (L : A → H4 Q) (u : ∀ l, TwistGap.qn ratR (L l) = ratR.one) (s : Q) (H : ∀ l, Nb ratR ratO (m1 ratR (L l)) s) (q : A × A × A × A) : ratO.le (df1 L q) (ratR.mul (s4 s) (s4 s)) := by
  have un : ∀ l, TwistGap.qn ratR (qc ratR (L l)) = ratR.one := fun l => (RectStokes.qn_qc ratR _).trans (u l)
  have a := nb_p _ _ (un q.2.2.2) _ _ (nb_p _ _ (un q.2.2.1) _ _ (nb_p _ _ (u q.2.1) _ _ (H q.1) (H q.2.1)) (nb_c _ _ (H q.2.2.1))) (nb_c _ _ (H q.2.2.2))
  have e := CurlMove.qn_m1 ratR (plq ratR L q) (BoxHol.plq_un L u q)
  have b := a.2
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) b
  exact e.symm

/-- **the action near 1** -/
theorem near_ad {i j : Nat} (L : Nat × Bx i j → H4 Q) (u : ∀ l, TwistGap.qn ratR (L l) = ratR.one) (s : Q) (H : ∀ l, Nb ratR ratO (m1 ratR (L l)) s) : ratO.le (Ad i j L) (ratR.mul (nP i j) (ratR.mul (s4 s) (s4 s))) :=
  BoxLow.sm_t (df1 L) (ratR.mul (s4 s) (s4 s)) (fun q => plq_n L u s H q) (BoxPlq.PL (BoxAt.nB i j) (BoxPlq.lb i j) BoxPlq.D6)

theorem t1 (i j : Nat) (d : Nat) (z : Bx i j) : tB' i u1 j u1 u1 u1 d z = u1 := by
  rw [BoxHol.tB_cl]
  match d with
  | 0 =>
    show RingShift.el u1 (fun _ => u1) (RingShift.sc i z.1) = u1
    cases RingShift.sc i z.1 <;> rfl
  | 1 =>
    show RingShift.el u1 (fun _ => u1) (RingShift.sc j z.2.1) = u1
    cases RingShift.sc j z.2.1 <;> rfl
  | 2 =>
    show RingShift.el u1 (fun _ => u1) (RingShift.sc j z.2.2.1) = u1
    cases RingShift.sc j z.2.2.1 <;> rfl
  | 3 =>
    show RingShift.el u1 (fun _ => u1) (RingShift.sc j z.2.2.2) = u1
    cases RingShift.sc j z.2.2.2 <;> rfl
  | _ + 4 => rfl

theorem y0_1 {i j : Nat} (Y : Nat × Bx i j → H4 Q) (l : Nat × Bx i j) : y0 u1 u1 u1 u1 Y l = Y l := by
  unfold BasePlain.y0
  rw [t1]
  have e : TwistGap.qc ratR (tt ratR u1) = qo ratR := by
    apply h4_ext <;> (dsimp only [tt, u1, TwistGap.qc, qo, TwistGap.ng]; try lib_ring)
  rw [e]
  exact RectStokes.one_qm ratR _

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- the configuration 1 -/
def b1 : Cf ratR S.b := bs u1 u1 u1 u1 CellLat.n2_u CellLat.n2_u CellLat.n2_u CellLat.n2_u S

variable (io : Q) (i0 : ratO.le ratR.zero io) (M N : Nat) (K' : Q) (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K')
  (k1 k2 : Nat) (u s : Q) (u0 : ratO.le ratR.zero u) (s0 : ratO.le ratR.zero s) (hk : ratO.le ratR.one (ratR.mul (cN ratR k1) u)) (hs : ratO.le (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.mul s s))
  (a : Q) (ha : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) (ratR.mul (s4 s) (s4 s)))) a) (hKa : ratO.le a K')
  (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratR.mul δ (pwR ratR (ratR.add ratR.one ratR.one) k2) = ratR.one)

include i0 hK u0 s0 hk hs ha hKa δ0 hδ in
/-- the weight at a configuration -/
theorem pt (y : Cf ratR S.b) : ratO.le (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg a))) (gf (k1 * k2) S.b (b1 S) y)) (ratR.add (fw S (N + 1) (lam io M) K' y) (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg a))) δ)) := by
  have p0 := to_sub ratR ratO _ _ hKa
  have e0 := ex_nn (N + 1) _ p0
  have f0 := CellLat.fw0 S io i0 M N K' hK y
  have l0 : ratO.le ratR.zero (lam io M) := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO CellGrid.o1 (M + 1)) i0
  cases BasePlain.split S.b k1 k2 (b1 S) y u u0 hk with
  | inl n =>
    have g1 := BmpMean.gf_1 (k1 * k2) S.b (b1 S) y
    have H : ∀ l, Nb ratR ratO (m1 ratR (yc S y l)) s := fun l => by
      have q := BasePlain.sees u1 u1 u1 u1 CellLat.n2_u CellLat.n2_u CellLat.n2_u CellLat.n2_u S y u s s0 hs n l
      rw [y0_1] at q
      exact q
    have c := ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 (near_ad (yc S y) (GridCfg.yc_u S y) s H)) ha
    have m : ratO.le (ex (N + 1) (ratR.add K' (ratR.neg a))) (fw S (N + 1) (lam io M) K' y) := by
      refine TrunStep.ex_mo (N + 1) _ _ p0 (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ c) ?_)
      generalize ratR.mul (lam io M) (Ad i j (yc S y)) = x
      lib_ring
    generalize ex (N + 1) (ratR.add K' (ratR.neg a)) = E at e0 m ⊢
    generalize fw S (N + 1) (lam io M) K' y = f at m f0 ⊢
    generalize gf (k1 * k2) S.b (b1 S) y = g at g1 ⊢
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ g1)) (to_sub ratR ratO _ _ m)) (ratO.mul_nonneg _ _ e0 δ0)) (by lib_ring)
  | inr q =>
    have y1 := ExpProdTail.mul_le_l ratR ratO _ δ0 q
    rw [← ratR.mul_assoc, hδ, ratR.one_mul, ratR.mul_comm, ratR.one_mul] at y1
    generalize ex (N + 1) (ratR.add K' (ratR.neg a)) = E at e0 ⊢
    generalize fw S (N + 1) (lam io M) K' y = f at f0 ⊢
    generalize gf (k1 * k2) S.b (b1 S) y = g at y1 ⊢
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ f0 (ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ y1))) (by lib_ring)

variable (wq : Un ratR → Q) (lq : List (Un ratR)) (Dq : Nat) (wp : ∀ x, ratO.le ratR.zero (wq x)) (w1 : sm ratR wq lq = ratR.one) (hinv : ∀ f, Pd Dq f → Ri ratR (unG ratR) wq lq f ∧ Li ratR (unG ratR) wq lq f)
  (hkk : k1 * k2 ≤ Dq)

include i0 hK u0 s0 hk hs ha hKa δ0 hδ wp w1 hinv hkk in
/-- **the mean of the weight from below** -/
theorem low : ratO.le (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg a))) (ratR.add (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S.b) (ratR.neg δ))) (I ratR (wn wq S.b) (ln lq S.b) (fw S (N + 1) (lam io M) K')) := by
  have W := LinkInv.wn_nn wq wp S.b
  have h := GridAve.I_mo (wn wq S.b) (ln lq S.b) W _ _ (fun y _ => pt S io i0 M N K' hK k1 k2 u s u0 s0 hk hs a ha hKa δ δ0 hδ y)
  rw [GridAve.I_ml, GridAve.I_ad, TreeWt.cs1 (wn wq S.b) (ln lq S.b) (LinkInv.wn_one wq lq w1 S.b), BmpMean.mean (w := wq) (l := lq) (D := Dq) hinv (k1 * k2) hkk S.b (b1 S)] at h
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) ?_
  generalize ex (N + 1) (ratR.add K' (ratR.neg a)) = E
  generalize I ratR (wn wq S.b) (ln lq S.b) (fw S (N + 1) (lam io M) K') = z
  generalize pwR ratR (LinkMass.ck wq lq (k1 * k2)) S.b = v
  lib_ring

include i0 hK u0 s0 hk hs ha hKa δ0 hδ wp w1 hinv hkk in
/-- **the remainder is at most half** -/
theorem zl (G : Nat) (S0 : Q)
    (hz : ratO.le (ratR.add (ex (N + 1) (ratR.add K' (ratR.neg S0))) (ex (N + 1) (ratR.add K' (ratR.neg S0)))) (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg a))) (ratR.add (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S.b) (ratR.neg δ)))) :
    ratO.le (ratR.add (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 G) (T.b + S.b) (fun _ => ratR.one))) (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 G) (T.b + S.b) (fun _ => ratR.one))))
      (ratR.mul (cN ratR (pts G (T.b + S.b)).length) (I ratR (wn wq S.b) (ln lq S.b) (fw S (N + 1) (lam io M) K'))) := by
  have h := ratO.le_trans _ _ _ hz (low S io i0 M N K' hK k1 k2 u s u0 s0 hk hs a ha hKa δ δ0 hδ wq lq Dq wp w1 hinv hkk)
  have n0 := SU2CharExp.cN_nn ratR ratO o1 (pts G (T.b + S.b)).length
  rw [← GridCfg.sm_pts, ← GridCfg.pts_n]
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ n0 (to_sub ratR ratO _ _ h)) ?_
  generalize cN ratR (pts G (T.b + S.b)).length = n
  generalize ex (N + 1) (ratR.add K' (ratR.neg S0)) = E
  generalize I ratR (wn wq S.b) (ln lq S.b) (fw S (N + 1) (lam io M) K') = z
  lib_ring
end

end BoxFloor
#print axioms BoxFloor.o1
#print axioms BoxFloor.m1_mul
#print axioms BoxFloor.m1_qc
#print axioms BoxFloor.nb_p
#print axioms BoxFloor.nb_c
#print axioms BoxFloor.plq_n
#print axioms BoxFloor.near_ad
#print axioms BoxFloor.t1
#print axioms BoxFloor.y0_1
#print axioms BoxFloor.pt
#print axioms BoxFloor.low
#print axioms BoxFloor.zl
