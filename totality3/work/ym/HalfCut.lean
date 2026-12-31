/-
  ym/HalfCut — T45, CL1-b3 (Band0, region of BandP, step 47m-13c): the closed paths with a cut step against one half of the trace.
  U is a cut of the kernel V of the pairs with V - U ≤ δ e d E, where E is the largest value of the exponential of the action.
    wa_le   the averaged kernel is at most e d E
    kk_mu   the powers of a product
    half    **the cut closed paths among the first i + 1 steps carry at most one half of the trace, if E^(N+1) ≤ B TG(N) and 2 (i + 1) δ d^(N+1) B ≤ 1**, N = i + n + 1
    loss    so TG(N)² ≤ 4 ρ |C| TG(2 N + 1) for the slice, from the exchange inequality for U and V in the cells C
  The first condition is the lower bound of the trace (ym/PsiNum), the second is a condition on numbers.  The exchange inequality is a hypothesis.
  Lean 4 core only, no axioms.
-/
import ym.CutWt
import ym.SliceRed

namespace HalfCut

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv LinkInv PolyMap PolyLoss
open SliceGp (Un Cf unG)
open GaugeAct (ga)
open EnBase (Cp)
open TreeKer (prl prw pe)
open TreeWt (Lf)
open TreeBox (TF TG)
open TrunStep (Ve)
open KerPt (fi Vp)
open InvBox (D0 Dx)
open RotBox (Wa)
open SliceRed (ps2 Ws)
open HolMove (kk)
open SU2Char (cN)

theorem kk_mu (e d E : Q) : ∀ n, kk ratR (ratR.mul (ratR.mul e d) E) n = ratR.mul (pe ratR e (n + 1)) (ratR.mul (pe ratR d (n + 1)) (kk ratR E n))
  | 0 => by
    show ratR.mul (ratR.mul e d) E = ratR.mul (ratR.mul e ratR.one) (ratR.mul (ratR.mul d ratR.one) E)
    lib_ring
  | n + 1 => by
    show ratR.mul (ratR.mul (ratR.mul e d) E) (kk ratR (ratR.mul (ratR.mul e d) E) n) = ratR.mul (ratR.mul e (pe ratR e (n + 1))) (ratR.mul (ratR.mul d (pe ratR d (n + 1))) (ratR.mul E (kk ratR E n)))
    rw [kk_mu e d E n]
    generalize pe ratR e (n + 1) = x
    generalize pe ratR d (n + 1) = y
    generalize kk ratR E n = z
    lib_ring

/-- the numbers -/
theorem num (T η δ K' kn c pe1 pd kE G F B : Q) (hT : ratO.le T (ratR.mul η kn)) (hη : ratO.le η (ratR.mul δ K')) (kn0 : ratO.le ratR.zero kn) (c0 : ratO.le ratR.zero c) (δ0 : ratO.le ratR.zero δ)
    (pe0 : ratO.le ratR.zero pe1) (pd0 : ratO.le ratR.zero pd) (G0 : ratO.le ratR.zero G) (hk : ratR.mul K' kn = ratR.mul pe1 (ratR.mul pd kE)) (hB : ratO.le kE (ratR.mul G B)) (hF : ratO.le G F)
    (h : ratO.le (ratR.mul (ratR.mul (ratR.add c c) δ) (ratR.mul pd B)) ratR.one) : ratO.le (ratR.add (ratR.mul c T) (ratR.mul c T)) (ratR.mul pe1 F) := by
  have two : ratO.le ratR.zero (ratR.add c c) := nn_add ratR ratO _ _ c0 c0
  have a1 : ratO.le T (ratR.mul δ (ratR.mul pe1 (ratR.mul pd kE))) := by
    refine ratO.le_trans _ _ _ hT ?_
    rw [← hk]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hη) kn0) ?_
    lib_ring
  have a2 : ratO.le (ratR.mul (ratR.add c c) T) (ratR.mul (ratR.add c c) (ratR.mul δ (ratR.mul pe1 (ratR.mul pd kE)))) := CutWt.ml _ _ _ two a1
  have a3 : ratO.le (ratR.mul (ratR.add c c) (ratR.mul δ (ratR.mul pe1 (ratR.mul pd kE)))) (ratR.mul (ratR.mul (ratR.mul (ratR.add c c) δ) (ratR.mul pd B)) (ratR.mul pe1 G)) := by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ two δ0) (ratO.mul_nonneg _ _ pe0 pd0)) (to_sub ratR ratO _ _ hB)) ?_
    lib_ring
  have a4 : ratO.le (ratR.mul (ratR.mul (ratR.mul (ratR.add c c) δ) (ratR.mul pd B)) (ratR.mul pe1 G)) (ratR.mul pe1 G) := by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) (ratO.mul_nonneg _ _ pe0 G0)) ?_
    generalize ratR.mul (ratR.mul (ratR.add c c) δ) (ratR.mul pd B) = x
    lib_ring
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ a2 (ratO.le_trans _ _ _ a3 (ratO.le_trans _ _ _ a4 (CutWt.ml _ _ _ pe0 hF))))
  lib_ring

section
variable (nl m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P0 : List (Nat × Nat × Nat × Nat)) (k0 : Nat) (d e : Q) (Kt : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR))
variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one) (d0 : ratO.le ratR.zero d) (e0 : ratO.le ratR.zero e)
variable (Ex : Q) (hE : ∀ x y : Cf ratR nl, ratO.le (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x y) Ex)

include a0 b0 d0 e0 in
theorem vp_nn (x y : Cp nl m) : ratO.le ratR.zero (Vp nl m a b s t L P0 k0 d e Kt x y) :=
  ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e0 d0) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (CutWt.fi_1 nl m k0 x.2).1 (CutWt.fi_1 nl m k0 y.2).1)
    (TrunStep.ve_nn nl _ _ L P0 (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0) Kt _ _))

include a0 b0 d0 e0 hE in
theorem vp_le (x y : Cp nl m) : ratO.le (Vp nl m a b s t L P0 k0 d e Kt x y) (ratR.mul (ratR.mul e d) Ex) := by
  have fx := CutWt.fi_1 nl m k0 x.2
  have fy := CutWt.fi_1 nl m k0 y.2
  have vn := TrunStep.ve_nn nl (ratR.add a a) (ratR.add b b) L P0 (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0) Kt x.2 (ga m nl s t y.1 y.2)
  refine CutWt.ml _ _ _ (ratO.mul_nonneg _ _ e0 d0) ?_
  have f2 : ratO.le (ratR.mul (fi nl m k0 x.2) (fi nl m k0 y.2)) ratR.one :=
    ratO.le_trans _ _ _ (TwGroup.mul2 ratR ratO _ _ _ _ fx.1 fy.1 fx.2 fy.2) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _))
  exact ratO.le_trans _ _ _ (TwGroup.mul2 ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ fx.1 fy.1) vn f2 (hE _ _)) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _))

include a0 b0 w0 d0 e0 in
theorem wa_nn (x y : Cp nl m) : ratO.le ratR.zero (Wa nl m a b s t L P0 k0 d e Kt w1 l1 x y) :=
  I_nn ratR ratO _ _ (wn_nn w1 w0 1) _ (fun g => vp_nn nl m a b s t L P0 k0 d e Kt a0 b0 d0 e0 x _)

include a0 b0 w0 w11 d0 e0 hE in
/-- **the averaged kernel** -/
theorem wa_le (x y : Cp nl m) : ratO.le (Wa nl m a b s t L P0 k0 d e Kt w1 l1 x y) (ratR.mul (ratR.mul e d) Ex) :=
  ratO.le_trans _ _ _ (I_mo ratR ratO _ _ (wn_nn w1 w0 1) _ (fun _ => ratR.mul (ratR.mul e d) Ex) (fun g => vp_le nl m a b s t L P0 k0 d e Kt a0 b0 d0 e0 Ex hE x _))
    (R2aAbs.leq ratR ratO _ _ (LargeCut.av_c ratR _ _ (wn_one w1 l1 w11 1) _))

variable (hL : ∀ l, l ∈ L → l < nl) (hP : ∀ p, p ∈ P0 → GaugeAct.Cl nl s t p)
variable (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (e1 : Dx m a b L P0 k0 Kt ≤ E) (e2 : nl * (D0 a b L P0 Kt * 2) ≤ E)
variable (hm : m ≤ nl) (H : ∀ i, i < m → Lf (s i) (t i) i) (hd : ratR.mul (MomSize.pw ratR (I ratR w1 l1 (ps2 k0)) m) d = ratR.one) (m1 : 1 ≤ m)
variable (hs : ∀ l, l < nl → s l < m + 1) (ht : ∀ l, l < nl → t l < m + 1)
variable (wp : ∀ z, ratO.le ratR.zero (prw ratR (wn w1 nl) (wn w1 m) z)) (wp1 : sm ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) = ratR.one)
variable (U : Cp nl m → Cp nl m → Q) (δ : Q) (δ0 : ratO.le ratR.zero δ) (hU : ∀ x y, ratO.le (ratR.add (Vp nl m a b s t L P0 k0 d e Kt x y) (ratR.neg (U x y))) (ratR.mul δ (ratR.mul (ratR.mul e d) Ex)))
variable (i n : Nat) (B : Q) (hB : ratO.le (kk ratR Ex (i + n + 1)) (ratR.mul (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1)) B))
variable (hδ : ratO.le (ratR.mul (ratR.mul (ratR.add (cN ratR (i + 1)) (cN ratR (i + 1))) δ) (ratR.mul (pe ratR d (i + n + 1 + 1)) B)) ratR.one) (Ex0 : ratO.le ratR.zero Ex)

include a0 b0 w0 w11 d0 e0 hE hL hP hq e1 e2 hm H hd m1 hs ht wp wp1 δ0 hU hB hδ Ex0 in
/-- **the cut closed paths against the trace** -/
theorem half : ratO.le (ratR.add (ratR.mul (cN ratR (i + 1)) (OneAv.Tq ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P0 k0 d e Kt) U (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (i + n)))
      (ratR.mul (cN ratR (i + 1)) (OneAv.Tq ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P0 k0 d e Kt) U (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (i + n))))
    (I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) (i + n + 1) p p)) := by
  have K0 : ratO.le ratR.zero (ratR.mul (ratR.mul e d) Ex) := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e0 d0) Ex0
  have Wn := wa_nn nl m a b s t L P0 k0 d e Kt w1 l1 a0 b0 w0 d0 e0
  have T := CutWt.tq_le ratR ratO (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P0 k0 d e Kt) U (Wa nl m a b s t L P0 k0 d e Kt w1 l1) _ _ hU wp wp1 Wn (ratO.mul_nonneg _ _ δ0 K0) K0
    (wa_le nl m a b s t L P0 k0 d e Kt w1 l1 a0 b0 w0 w11 d0 e0 Ex hE) (i + n)
  have G0 : ratO.le ratR.zero (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1)) :=
    I_nn ratR ratO _ _ (wn_nn w1 w0 nl) _ (fun x => PathShift.pow_nn ratR ratO _ _ _ (wn_nn w1 w0 nl) (fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 (m + 1)) _ (fun h => TrunStep.ve_nn nl _ _ L P0 (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0) Kt _ _)) (i + n + 1) x x)
  have F := SliceRed.tlo nl m a b s t L P0 k0 d Kt w1 l1 hL hP a0 b0 w0 w11 E hq e1 e2 hm H d0 hd m1 (i + n + 1)
  rw [PairTr.tr nl m a b s t L P0 k0 d e Kt w1 l1 hL hP E hq e1 e2 hs ht w11 (i + n + 1)]
  refine ratO.le_trans _ _ _ (num _ _ δ (ratR.mul (ratR.mul e d) Ex) (kk ratR (ratR.mul (ratR.mul e d) Ex) (i + n)) (cN ratR (i + 1)) (pe ratR e (i + n + 1 + 1)) (pe ratR d (i + n + 1 + 1)) (kk ratR Ex (i + n + 1)) _ _ B T (ratO.le_refl _)
    (HolMove.kk_nn ratR ratO _ K0 (i + n)) (B2Box.cN_nn ratR ratO (GaussPos.one_nn ratR ratO) _) δ0 (TreeKer.pe_nn e e0 _) (TreeKer.pe_nn d d0 _) G0 (kk_mu e d Ex (i + n + 1)) hB F hδ) ?_
  exact R2aAbs.leq ratR ratO _ _ (congrArg (ratR.mul (pe ratR e (i + n + 1 + 1))) (SliceRed.tfe nl m k0 d w1 l1 (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1)).symm)

variable (j : Q) (j0 : ratO.le ratR.zero j) (hj : ratR.mul e j = ratR.one) (U0 : ∀ x y, ratO.le ratR.zero (U x y)) (UV : ∀ x y, ratO.le (U x y) (Vp nl m a b s t L P0 k0 d e Kt x y))
variable (C : List (List (Cp nl m))) (hC : ∀ f : Cp nl m → Q, sm ratR f (BoxModes.li (fun c => c) C) = sm ratR f (prl (ln l1 nl) (ln l1 m))) (ρ : Q) (ρ0 : ratO.le ratR.zero ρ)
  (Hw : OneWay.Ow ratR ratO C (pow ratR (prw ratR (wn w1 nl) (wn w1 m)) U (prl (ln l1 nl) (ln l1 m)) i) (pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) i) ρ)

include a0 b0 w0 w11 d0 e0 hE hL hP hq e1 e2 hm H hd m1 hs ht wp wp1 δ0 hU hB hδ Ex0 j0 hj U0 UV hC ρ0 Hw in
/-- **the loss of the slice from the exchange in the cells** -/
theorem loss : ratO.le (ratR.mul (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1)) (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1)))
    (ratR.mul (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) ρ) (cN ratR C.length)) (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1 + (i + n + 1) + 1))) := by
  have h1 := GaussPos.one_nn ratR ratO
  have h2 := nn_add ratR ratO _ _ h1 h1
  refine SliceRed.red nl m a b s t L P0 k0 d e Kt w1 l1 hL hP a0 b0 w0 w11 E hq e1 e2 hm H d0 hd m1 hs ht j j0 hj (i + n + 1) _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ h2 h2) ρ0) (B2Box.cN_nn ratR ratO h1 _)) ?_
  exact RotBox.box nl m a b s t L P0 k0 d e Kt hL hP w1 l1 E hq e1 e2 w0 w11 U U0 UV wp i n C hC ρ ρ0 Hw
    (half nl m a b s t L P0 k0 d e Kt w1 l1 a0 b0 w0 w11 d0 e0 Ex hE hL hP E hq e1 e2 hm H hd m1 hs ht wp wp1 U δ δ0 hU i n B hB hδ Ex0)
end

end HalfCut
#print axioms HalfCut.kk_mu
#print axioms HalfCut.num
#print axioms HalfCut.vp_nn
#print axioms HalfCut.vp_le
#print axioms HalfCut.wa_nn
#print axioms HalfCut.wa_le
#print axioms HalfCut.half
#print axioms HalfCut.loss
