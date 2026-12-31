/-
  ym/RhoNum — T45, CL1-b3 (Band0, region of BandP, step 47m-14c): the ratio of neighbouring traces of the slice as a number.
  E is the largest value of the exponential of the action, i = 1/E, and Φ the cost of one step in the lower bound of the trace (ym/PsiNum).
    kk_pw    the powers of the bound of a kernel
    ph       Φ^(2^(p+2)) = (Φ⁴)^(2^p)
    rho      **if G(2^(p+1) − 1) ≤ E^(2^(p+1)) and E^(2^(p+2)) ≤ G(2^(p+2) − 1) Φ^(2^(p+2)) then G(2^(p+1) − 1) ≤ ρ^(2^p) G(2^(p+2) − 1) with ρ = Φ⁴ i²**, and the last value is not 0
    er       E² ρ = Φ⁴: neither E nor the number of steps is left
    slice    the same for the traces of the slice
    half     **the cut closed paths carry at most one half of the trace if 2 (i + 1) δ d² Φ⁴ ≤ 1**, for 2^(p+2) steps
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CutOne
import ym.PsiNum
import ym.SlicePath
import ym.LossBox

namespace RhoNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv LinkInv PolyMap PolyLoss
open SliceGp (Un Cf unG)
open EnBase (Cp)
open TreeKer (prl prw pe)
open TreeWt (Lf)
open TreeBox (TG)
open TrunStep (Ve Mx)
open KerPt (Vp)
open InvBox (D0 Dx)
open RotBox (Wa)
open SliceRed (ps2 Ws)
open SliceLoss (dgr)
open GaugeFix (Tree)
open HolMove (kk)
open SU2Char (cN)
open FormPow (ix)
open PsiNum (C2)

theorem kk_pw (E : Q) : ∀ n, kk ratR E n = SemiConv.pw ratR E (n + 1)
  | 0 => by
    show E = ratR.mul E ratR.one
    rw [ratR.mul_comm, ratR.one_mul]
  | n + 1 => by
    show ratR.mul E (kk ratR E n) = ratR.mul E (SemiConv.pw ratR E (n + 1))
    rw [kk_pw E n]

theorem pw_c (a : Nat) : ∀ n, SemiConv.pw ratR (cN ratR a) n = cN ratR (a ^ n)
  | 0 => BoxNum.c1.symm
  | n + 1 => by
    show ratR.mul (cN ratR a) (SemiConv.pw ratR (cN ratR a) n) = cN ratR (a ^ n * a)
    rw [pw_c a n, SU2CharExp.cN_mul ratR (a ^ n) a, ratR.mul_comm]

theorem ph (Φ p : Nat) : Φ ^ 2 ^ (p + 2) = (Φ ^ 4) ^ 2 ^ p := by
  rw [← BoxNum.pm]
  refine congrArg (fun q => Φ ^ q) ?_
  show 2 ^ p * 2 * 2 = 4 * 2 ^ p
  generalize 2 ^ p = x
  lib_nat

theorem pw_1 (x y : Q) (h : ratR.mul x y = ratR.one) : ∀ n, ratR.mul (SemiConv.pw ratR x n) (SemiConv.pw ratR y n) = ratR.one
  | 0 => ratR.one_mul _
  | n + 1 => by
    refine Eq.trans (b := ratR.mul (ratR.mul x y) (ratR.mul (SemiConv.pw ratR x n) (SemiConv.pw ratR y n))) ?_ ?_
    · show ratR.mul (ratR.mul x (SemiConv.pw ratR x n)) (ratR.mul y (SemiConv.pw ratR y n)) = _
      generalize SemiConv.pw ratR x n = a
      generalize SemiConv.pw ratR y n = b
      lib_ring
    · rw [h, pw_1 x y h n, ratR.one_mul]

/-- the ratio -/
def Rh (Φ : Nat) (i : Q) : Q := ratR.mul (cN ratR (Φ ^ 4)) (ratR.mul i i)

theorem rh_nn (Φ : Nat) (i : Q) (i0 : ratO.le ratR.zero i) : ratO.le ratR.zero (Rh Φ i) := ratO.mul_nonneg _ _ (CellPick.cn_nn _) (ratO.mul_nonneg _ _ i0 i0)

theorem er (Φ : Nat) (E i : Q) (h : ratR.mul E i = ratR.one) : ratR.mul (ratR.mul E E) (Rh Φ i) = cN ratR (Φ ^ 4) := by
  unfold Rh
  generalize cN ratR (Φ ^ 4) = c
  refine Eq.trans (b := ratR.mul c (ratR.mul (ratR.mul E i) (ratR.mul E i))) (by lib_ring) ?_
  rw [h]
  lib_ring

/-- the algebra -/
theorem alg (g1 g2 X Y C : Q) (h : ratR.mul X Y = ratR.one) (h1 : ratO.le g1 (ratR.mul X X)) (h2 : ratO.le (ratR.mul (ratR.mul X X) (ratR.mul X X)) (ratR.mul g2 C)) :
    ratO.le g1 (ratR.mul (ratR.mul C (ratR.mul Y Y)) g2) := by
  refine ratO.le_trans _ _ _ h1 (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (TrRat.sqn ratR ratO Y) (to_sub ratR ratO _ _ h2)) ?_)
  have e : ratR.mul X X = ratR.mul (ratR.mul (ratR.mul X Y) (ratR.mul X Y)) (ratR.mul X X) := by
    rw [h]
    lib_ring
  refine Eq.trans (congrArg (fun z => ratR.add (ratR.mul (ratR.mul C (ratR.mul Y Y)) g2) (ratR.neg z)) e) ?_
  lib_ring

theorem alg0 (g2 Z Y C : Q) (h : ratR.mul Z Y = ratR.one) (h2 : ratO.le Z (ratR.mul g2 C)) (Y0 : ratO.le ratR.zero Y) : g2 ≠ ratR.zero := fun e => by
  have a := ratO.mul_nonneg _ _ Y0 (to_sub ratR ratO _ _ h2)
  have b : ratO.le ratR.one ratR.zero := by
    refine of_cert ratR ratO _ _ _ a ?_
    rw [e]
    refine Eq.trans (b := ratR.add ratR.zero (ratR.neg (ratR.mul Z Y))) ?_ (by lib_ring)
    rw [h]
  exact HaarGenS.one_ne (ratO.le_antisymm _ _ b (GaussPos.one_nn ratR ratO))

/-- **the ratio of neighbouring traces** -/
theorem rho (G : Nat → Q) (E i : Q) (i0 : ratO.le ratR.zero i) (h : ratR.mul E i = ratR.one) (Φ p : Nat) (h1 : ratO.le (G (ix p + ix p + 1)) (kk ratR E (ix p + ix p + 1)))
    (h2 : ratO.le (kk ratR E (ix (p + 2))) (ratR.mul (G (ix (p + 2))) (cN ratR (Φ ^ 2 ^ (p + 2))))) :
    ratO.le (G (ix p + ix p + 1)) (ratR.mul (SemiConv.pw ratR (Rh Φ i) (ix p + 1)) (G (ix (p + 2)))) ∧ G (ix (p + 2)) ≠ ratR.zero := by
  have q := LossBox.ix1 p
  have e2 : SemiConv.pw ratR E (ix p + ix p + 1 + 1) = ratR.mul (SemiConv.pw ratR E (ix p + 1)) (SemiConv.pw ratR E (ix p + 1)) := by
    rw [← SemiConv.pw_ad]
    exact congrArg (SemiConv.pw ratR E) (by lib_nat)
  have e4 : SemiConv.pw ratR E (ix (p + 2) + 1) = ratR.mul (SemiConv.pw ratR E (ix p + ix p + 1 + 1)) (SemiConv.pw ratR E (ix p + ix p + 1 + 1)) := by
    rw [← SemiConv.pw_ad]
    refine congrArg (SemiConv.pw ratR E) ?_
    show ix p + ix p + 1 + (ix p + ix p + 1) + 1 + 1 = _
    lib_nat
  have eC : cN ratR (Φ ^ 2 ^ (p + 2)) = SemiConv.pw ratR (cN ratR (Φ ^ 4)) (ix p + 1) := by rw [pw_c, q, ph]
  have eR : SemiConv.pw ratR (Rh Φ i) (ix p + 1) = ratR.mul (SemiConv.pw ratR (cN ratR (Φ ^ 4)) (ix p + 1)) (ratR.mul (SemiConv.pw ratR i (ix p + 1)) (SemiConv.pw ratR i (ix p + 1))) := by
    unfold Rh
    rw [SemiConv.pw_mu, SemiConv.pw_mu]
  have xy := pw_1 E i h (ix p + 1)
  rw [kk_pw, e2] at h1
  have h3 := h2
  rw [kk_pw, e4, e2, eC] at h2
  rw [kk_pw] at h3
  refine ⟨?_, alg0 _ _ _ _ (pw_1 E i h (ix (p + 2) + 1)) h3 (SemiConv.pw_nn ratR ratO (GaussPos.one_nn ratR ratO) i i0 _)⟩
  rw [eR]
  exact alg _ _ _ _ _ xy h1 h2

section
variable (n j m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d' : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR))
variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → GaugeAct.Cl (n + j + m) s t p) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
variable (M : Nat) (hE : M + 11 + 12 * D0 a b L P (N + (d' + 1)) ≤ E) (hE' : (n + j + m) * (D0 a b L P (N + (d' + 1)) * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree (m + 1) m s t)
variable (p : Nat)
variable (w : Nat) (ow : 1 ≤ w) (θ : Q) (hθ : ratR.mul (cN ratR w) θ = ratR.one) (u M0 : Nat) (hu : u + 1 = 4 * (w * w)) (hM0 : M0 + 7 = (u + 1) * (12 * (u + 1))) (hMD : M0 + 7 + 4 ≤ D)
  (S : Nat) (hS : ratO.le (Mx (ratR.add a a) (ratR.add b b) L P) (cN ratR S)) (h16 : 16 * S ≤ w * w) (w16 : 16 ≤ w * w)

/-- the largest value of the kernel -/
def Em : Q := ExpGain.ex (N + (d' + 1)) (ratR.add (Mx (ratR.add a a) (ratR.add b b) L P) (Mx (ratR.add a a) (ratR.add b b) L P))
/-- the cost of one step -/
def Ph (nl m M0 : Nat) : Nat := 4 * (C2 M0 ^ (m + 1) * (C2 M0 ^ nl * C2 M0 ^ nl))

include a0 b0 in
theorem em_up (x y : Cf ratR (n + j + m)) : ratO.le (Ve (n + j + m) (ratR.add a a) (ratR.add b b) L P (N + (d' + 1)) x y) (Em a b L P N d') :=
  (SlicePath.ve_bd (n + j + m) (ratR.add a a) (ratR.add b b) L P (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0) (N + (d' + 1)) x y).2

include a0 b0 in
theorem em_nn : ratO.le ratR.zero (Em a b L P N d') := by
  have X0 := BoxNum.mx0 (ratR.add a a) (ratR.add b b) L P (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0)
  exact ExpGain.ex_nn _ _ (nn_add ratR ratO _ _ X0 X0)

variable (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul (Em a b L P N d') i = ratR.one)

include hL hP a0 b0 w0 w11 hq hx hE hE' hD T ow hθ hu hM0 hMD hS h16 w16 i0 hi in
/-- **the ratio of neighbouring traces of the slice** -/
theorem slice : ratO.le (TG w1 l1 (n + j + m) (Ws (n + j + m) m a b s t L P (N + (d' + 1)) w1 l1) (ix p + ix p + 1))
      (ratR.mul (SemiConv.pw ratR (Rh (Ph (n + j + m) m M0) i) (ix p + 1)) (TG w1 l1 (n + j + m) (Ws (n + j + m) m a b s t L P (N + (d' + 1)) w1 l1) (ix (p + 2)))) ∧
    TG w1 l1 (n + j + m) (Ws (n + j + m) m a b s t L P (N + (d' + 1)) w1 l1) (ix (p + 2)) ≠ ratR.zero := by
  have a2 := nn_add ratR ratO _ _ a0 a0
  have b2 := nn_add ratR ratO _ _ b0 b0
  have W0 := CutOne.ws_nn (n + j + m) m a b s t L P (N + (d' + 1)) w1 l1 a0 b0 w0
  have WK : ∀ x y, ratO.le (Ws (n + j + m) m a b s t L P (N + (d' + 1)) w1 l1 x y) (Em a b L P N d') := fun x y =>
    ratO.le_trans _ _ _ (I_mo ratR ratO _ _ (wn_nn w1 w0 (m + 1)) _ (fun _ => Em a b L P N d') (fun h => em_up n j m a b L P N d' a0 b0 x _)) (R2aAbs.leq ratR ratO _ _ (LargeCut.av_c ratR _ _ (wn_one w1 l1 w11 (m + 1)) _))
  have U := wn_one w1 l1 w11 (n + j + m)
  have h1 : ∀ k, ratO.le (TG w1 l1 (n + j + m) (Ws (n + j + m) m a b s t L P (N + (d' + 1)) w1 l1) k) (kk ratR (Em a b L P N d') k) := fun k =>
    ratO.le_trans _ _ _ (I_mo ratR ratO _ _ (wn_nn w1 w0 (n + j + m)) _ (fun _ => kk ratR (Em a b L P N d') k)
      (fun x => LargeCut.pow_le ratR ratO (wn w1 (n + j + m)) (ln l1 (n + j + m)) _ (wn_nn w1 w0 (n + j + m)) W0 U (Em a b L P N d') (em_nn a b L P N d' a0 b0) WK k x x))
      (R2aAbs.leq ratR ratO _ _ (LargeCut.av_c ratR _ _ U _))
  have tt := PsiNum.top (m + 1) n j m s t (ratR.add a a) (ratR.add b b) L P N d' w1 l1 (ix (p + 1)) hL hP a2 b2 w0 w11 E D hq hx M hE hE' hD T (p + 1) rfl w ow θ hθ u M0 hu hM0 hMD S hS h16 w16
  rw [TrLow.st_tr (m + 1) n j m s t (ratR.add a a) (ratR.add b b) L P N d' w1 l1 (ix (p + 1)) M hL hP a2 b2 w0 w11 E D hq hE hE' hD T] at tt
  exact rho (TG w1 l1 (n + j + m) (Ws (n + j + m) m a b s t L P (N + (d' + 1)) w1 l1)) _ i i0 hi (Ph (n + j + m) m M0) p (h1 _) tt

variable (k0 : Nat) (d e : Q) (d0 : ratO.le ratR.zero d) (e0 : ratO.le ratR.zero e) (e1 : Dx m a b L P k0 (N + (d' + 1)) ≤ E)
variable (H : ∀ i, i < m → Lf (s i) (t i) i) (hd : ratR.mul (MomSize.pw ratR (I ratR w1 l1 (ps2 k0)) m) d = ratR.one) (m1 : 1 ≤ m)
variable (hs : ∀ l, l < n + j + m → s l < m + 1) (ht : ∀ l, l < n + j + m → t l < m + 1)
variable (wp : ∀ z, ratO.le ratR.zero (prw ratR (wn w1 (n + j + m)) (wn w1 m) z))
variable (U : Cp (n + j + m) m → Cp (n + j + m) m → Q) (δ : Q) (δ0 : ratO.le ratR.zero δ)
  (hU : ∀ x y, ratO.le (ratR.add (Vp (n + j + m) m a b s t L P k0 d e (N + (d' + 1)) x y) (ratR.neg (U x y))) (ratR.mul δ (ratR.mul (ratR.mul e d) (Em a b L P N d'))))
variable (i1 n1 : Nat) (hN : i1 + n1 + 1 = ix (p + 2))
  (hδ : ratO.le (ratR.mul (ratR.mul (ratR.add (cN ratR (i1 + 1)) (cN ratR (i1 + 1))) δ) (ratR.mul (ratR.mul d d) (cN ratR (Ph (n + j + m) m M0 ^ 4)))) ratR.one)

include hL hP a0 b0 w0 w11 hq hx hE hE' hD T ow hθ hu hM0 hMD hS h16 w16 i0 hi d0 e0 e1 H hd m1 hs ht wp δ0 hU hN hδ in
/-- **the cut closed paths carry at most one half of the trace** -/
theorem half : ratO.le (ratR.add (ratR.mul (cN ratR (i1 + 1)) (OneAv.Tq ratR (prw ratR (wn w1 (n + j + m)) (wn w1 m)) (prl (ln l1 (n + j + m)) (ln l1 m)) (Vp (n + j + m) m a b s t L P k0 d e (N + (d' + 1))) U (Wa (n + j + m) m a b s t L P k0 d e (N + (d' + 1)) w1 l1) (i1 + n1)))
      (ratR.mul (cN ratR (i1 + 1)) (OneAv.Tq ratR (prw ratR (wn w1 (n + j + m)) (wn w1 m)) (prl (ln l1 (n + j + m)) (ln l1 m)) (Vp (n + j + m) m a b s t L P k0 d e (N + (d' + 1))) U (Wa (n + j + m) m a b s t L P k0 d e (N + (d' + 1)) w1 l1) (i1 + n1))))
    (I ratR (prw ratR (wn w1 (n + j + m)) (wn w1 m)) (prl (ln l1 (n + j + m)) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 (n + j + m)) (wn w1 m)) (Wa (n + j + m) m a b s t L P k0 d e (N + (d' + 1)) w1 l1) (prl (ln l1 (n + j + m)) (ln l1 m)) (i1 + n1 + 1) p p)) := by
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E D ED f hf)
  have e3 : 12 * D0 a b L P (N + (d' + 1)) ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  have q := slice n j m a b s t L P N d' w1 l1 hL hP a0 b0 w0 w11 E D hq hx M hE hE' hD T p w ow θ hθ u M0 hu hM0 hMD S hS h16 w16 i i0 hi
  have hN' : i1 + n1 = ix p + ix p + 1 + (ix p + ix p + 1) := Nat.succ.inj hN
  refine CutOne.half (n + j + m) m a b s t L P k0 d e (N + (d' + 1)) w1 l1 a0 b0 w0 w11 d0 e0 hL hP E hqE e1 hE' (Nat.le_add_left _ _) H hd m1 hs ht wp (Em a b L P N d') (em_up n j m a b L P N d' a0 b0) (em_nn a b L P N d' a0 b0) e3
    U δ δ0 hU i1 n1 (ix p) (ix p) p (LossBox.ix1 p) hN' (Rh (Ph (n + j + m) m M0) i) (rh_nn _ i i0) q.2 q.1 ?_
  rw [er (Ph (n + j + m) m M0) (Em a b L P N d') i hi]
  exact hδ
end

end RhoNum
#print axioms RhoNum.kk_pw
#print axioms RhoNum.pw_c
#print axioms RhoNum.ph
#print axioms RhoNum.pw_1
#print axioms RhoNum.rh_nn
#print axioms RhoNum.er
#print axioms RhoNum.alg
#print axioms RhoNum.alg0
#print axioms RhoNum.rho
#print axioms RhoNum.em_up
#print axioms RhoNum.em_nn
#print axioms RhoNum.slice
#print axioms RhoNum.half
