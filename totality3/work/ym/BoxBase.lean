/-
  ym/BoxBase — T45, CL1-b3 (Band0, region of BandP, step 47m-14e): the exchange inequality over one good base, for the kernel of the box.
  ym/BoxCut asks for HB, the exchange of the first points of two paths near one base.  Here it is put together from
    ym/BoxEx.box    the exchange for a second kernel with the conditions Lo and Iv2
    ym/LoBox.lo     Lo: the kernel of the box is at least the exponential of the energy near the base
    ym/InvBox.iv2   Iv2: the sums do not see a shift
    hb       **HB for every base with tree links 1 and plaquettes within p**, with the constant Rc of ym/BoxEx
  What is left are conditions on numbers which do not contain the base.  Lean 4 core only, no axioms.
-/
import ym.LoBox
import ym.OwBox

namespace BoxBase

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn qm qc)
open SheetSum (qo)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv LinkInv PolyMap PolyLoss
open SliceGp (Un Cf vl unG)
open EnBase (Cp E0)
open TreeKer (prl prw pe)
open InvBox (D0 Dx)
open SU2Char (cN)
open KerPt (Vp tl)
open ExpGain (ex)
open ExpSwap (Bd)
open NearQuad (four)
open ExchFirst (Ub)
open ExchNum (Gc)
open PtVec (Er)
open StpBox (Fl)
open BoxEx (Lat Rc F0)
open TreeExp (cp T4)

section
variable (nl m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (D : Q) (k0 N' : Nat) (d e : Q)
  (hL : ∀ l, l ∈ L → l < nl) (hP : ∀ p, p ∈ P → GaugeAct.Cl nl s t p) (Z : Lat nl m a b (cN ratR k0) s t L)
-- the kernel from below
variable (M εt K0 : Q) (hM : ratO.le ratR.zero M) (hεt : ratO.le ratR.zero εt) (hK : Bd M K0) (hw : ∀ x y : Cp nl m, Bd M (KerPt.ar nl m a b s t L P x y))
  (hz : ∀ x y : Cp nl m, Bd M (ratR.add (KerPt.Ma a b L P K0) (ratR.neg (E0 nl m a b (cN ratR k0) s t L P (tl m (fun i => i)) x y))))
  (hz1 : ∀ x y : Cp nl m, ratO.le (ratR.add K0 (KerPt.ar nl m a b s t L P x y)) M)
  (T : T4 M εt (N' + 1)) (hd : ratR.mul e d = ex (N' + 1) K0) (hV : ∀ x y : Cp nl m, ratO.le ratR.zero (Vp nl m a b s t L P k0 d e (N' + 1) x y))
-- the shifts
variable (ia i' : Q) (ia0 : ratO.le ratR.zero ia) (in0 : ratO.le ratR.zero i') (ha : ratR.mul ia a = ratR.one) (hn : ratR.mul i' (cN ratR k0) = ratR.one)
  (p : Q) (p0 : ratO.le ratR.zero p) (iv : V3 Q → Q) (l : Q) (hi : ∀ v, ratR.mul (CayLink.sv ratR v) (iv v) = ratR.one) (i0 : ∀ v, ratO.le ratR.zero (iv v)) (hl : ratR.add l l = ratR.one)
  (r β' τ : Q) (r0 : ratO.le ratR.zero r) (r1 : ratO.le (ratR.add r r) ratR.one) (β0 : ratO.le ratR.zero β') (τ1 : ratO.le (ratR.add τ τ) ratR.one)
  (hτ : ratO.le (ratR.mul (ratR.add β' (ratR.add r r)) (ratR.add β' (ratR.add r r))) (ratR.mul (cN ratR 4) τ))
  (hb3 : ratO.le (LoBox.B3 (LoBox.ln (k0 * 4) m + LoBox.ln (k0 * 4) m) τ) M) (hb6 : ratO.le (LoBox.B6 (LoBox.ln (k0 * 4) m + LoBox.ln (k0 * 4) m) τ) M)
  (θ ϑ : Q) (θ0 : ratO.le ratR.zero θ) (ϑ0 : ratO.le ratR.zero ϑ) (hθ : ratR.mul ϑ θ = ratR.one)
  (hθ1 : ratO.le (ratR.mul θ (ratR.mul (cp εt (LoBox.ln (k0 * 4) m + LoBox.ln (k0 * 4) m + 2)) (ex (N' + 1) (LoBox.B6 (LoBox.ln (k0 * 4) m + LoBox.ln (k0 * 4) m) τ)))) ratR.one)
-- the errors
variable (ε : Q) (ε0 : ratO.le ratR.zero ε) (h1 : ratO.le (Er ratR a b (cN ratR k0) L P (tl m (fun i => i)) β' (ratR.mul β' β') β' p) ε)
  (h2 : ratO.le (Er ratR a b (cN ratR k0) L P (tl m (fun i => i)) (ratR.add β' (ratR.add r r)) (ratR.add (ratR.add (ratR.mul β' β') (ratR.add (ratR.mul r r) (ratR.mul r r))) (ratR.mul β' (ratR.add r r))) (ratR.add β' (ratR.add r r)) p) ε)
  (ε' Gm : Q) (hG : ratO.le ratR.zero Gm) (hε : ratO.le ratR.zero ε')
  (h3 : ExchUni.Th (ratR.add M (ratR.add (ratR.add (F0 m a b (cN ratR k0) L P) (F0 m a b (cN ratR k0) L P)) (four ε))) ε' (N' + 1))
  (tw : ExchEnd.T2 (ratR.add (ratR.add (F0 m a b (cN ratR k0) L P) (F0 m a b (cN ratR k0) L P)) Gm) ε' (N' + 1))
-- the cell and the number of steps
variable (c0 σ : Q) (c00 : ratO.le ratR.zero c0) (cβ : ratO.le c0 β') (c2 : ratO.le (ratR.mul (ratR.add c0 c0) (ratR.add c0 c0)) (ratR.add ratR.one ratR.one)) (σ0 : ratO.le ratR.zero σ)
  (u1 : ratO.le (Ub ratR a b (cN ratR k0) L P (tl m (fun i => i)) (ratR.add (ratR.add c0 c0) (ratR.add c0 c0))) (ratR.mul a (ratR.mul σ σ)))
  (u2 : ratO.le (Ub ratR a b (cN ratR k0) L P (tl m (fun i => i)) (ratR.add (ratR.add c0 c0) (ratR.add c0 c0))) (ratR.mul (cN ratR k0) (ratR.mul σ σ)))
  (bx : ratO.le (PathSize.Bx ratR m σ) (ratR.add r r)) (bh : ratO.le (PathSize.Bh ratR m σ) (ratR.add r r))
  (κ κ' κ1 κ1' A1 : Q) (q0 : ratO.le ratR.zero κ) (q0' : ratO.le ratR.zero κ') (qe : ratR.mul κ κ' = ratR.one) (q1 : ratO.le ratR.zero κ1) (q1' : ratO.le ratR.zero κ1') (qe1 : ratR.mul κ1 κ1' = ratR.one)
  (N : Nat) (hN : 1 ≤ N) (A10 : ratO.le ratR.zero A1) (hA1 : ratO.le (Ub ratR a b (cN ratR k0) L P (tl m (fun i => i)) (ratR.add (ratR.add c0 c0) (ratR.add c0 c0))) (ratR.mul (cN ratR N) (FormSwap.tw ratR A1)))
  (hGm : ratO.le (Gc a b (cN ratR k0) L P (tl m (fun i => i)) κ κ' κ1 κ1' (Ub ratR a b (cN ratR k0) L P (tl m (fun i => i)) (ratR.add (ratR.add c0 c0) (ratR.add c0 c0))) A1 β' r) Gm)
-- the sums
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (e1 : Dx m a b L P k0 (N' + 1) ≤ E) (e2 : nl * (D0 a b L P (N' + 1) * 2) ≤ E)
  (wp : ∀ z, ratO.le ratR.zero (prw ratR (wn w1 nl) (wn w1 m) z))

include hL hP Z hM hεt hK hw hz hz1 T hd hV ia0 in0 ha hn p0 hi i0 hl r0 r1 β0 τ1 hτ hb3 hb6 θ0 ϑ0 hθ hθ1 ε0 h1 h2 hG hε h3 tw c00 cβ c2 σ0 u1 u2 bx bh q0 q0' qe q1 q1' qe1 hN A10 hA1 hGm hq e1 e2 wp in
/-- **the exchange over one good base** -/
theorem hb (B : Cf ratR nl) (hB : ∀ i, i ∈ tl m (fun i => i) → vl ratR nl B i = qo ratR) (fP : Fl ratR ratO (vl ratR nl B) P p) :
    OwBox.Hb nl m a b (cN ratR k0) s t L P D (KerPt.Ma a b L P K0) (N' + 1) (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P k0 d e (N' + 1)) N β' c0
      (Rc m a b (cN ratR k0) L P (N' + 1) r β' ε ε' ϑ κ κ' κ1 κ1' (Ub ratR a b (cN ratR k0) L P (tl m (fun i => i)) (ratR.add (ratR.add c0 c0) (ratR.add c0 c0))) A1 N) B :=
  fun y o e' yh yg og z z0 =>
  BoxEx.box nl m a b (cN ratR k0) s t L P D (KerPt.Ma a b L P K0) (N' + 1) Z ia i' ia0 in0 ha hn p p0 iv l hi i0 hl r β' r0 r1 β0 ε ε0 h1 h2 M ε' Gm hG hM hε hz h3 tw B hB fP N hN
    (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P k0 d e (N' + 1)) wp hV θ ϑ θ0 ϑ0 hθ
    (LoBox.lo nl m a b s t L P hL hP k0 d e M εt K0 hM hεt hK hw hz hz1 B hB iv l hi i0 hl r β' τ r0 τ1 hτ N' T hd hV hb3 hb6 θ θ0 hθ1)
    (InvBox.iv2 nl m a b s t L P k0 d e (N' + 1) w1 l1 E hq e1 e2)
    c0 σ c00 cβ c2 σ0 u1 u2 bx bh κ κ' κ1 κ1' A1 q0 q0' qe q1 q1' qe1 A10 hA1 hGm y o e' yh yg og z z0
end

end BoxBase
#print axioms BoxBase.hb
