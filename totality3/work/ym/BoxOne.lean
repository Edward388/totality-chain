/-
  ym/BoxOne — T45, CL1-b3 (Band0, region of BandP, step 47m-14h): the loss of the slice of the box under conditions on numbers only.
    hu'      ym/CutSize.hu for an order of truncation given by an equation
    one      **TG(N)² ≤ 4 θ^(2 i + 2) ρ₀ (number of cells) TG(2 N + 1)**, θ = cp ε (J + 1), ρ₀ the constant Rc of ym/BoxEx
  The hypotheses HB, hU and hθ of ym/BoxCut are supplied by ym/BoxBase, ym/CutSize and ym/EnNum.  No hypothesis on the kernel or on the paths is left:
  what remains is to choose the numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxCut
import ym.BoxBase
import ym.EnNum

namespace BoxOne

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 qn qm qc)
open SheetSum (qo)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv LinkInv PolyMap PolyLoss
open SliceGp (Un Cf unG vl)
open EnBase (Cp E0)
open TreeKer (prl prw pe)
open TreeWt (Lf)
open TreeBox (TG)
open TrunStep (Ve)
open KerPt (Vp tl)
open InvBox (D0 Dx)
open SliceRed (ps2 Ws)
open HolMove (kk)
open SU2Char (cN)
open BoxKer (cu)
open SliceTree (Pb)
open FibFlat (Nf)
open StepCut (kc Hh Rh)
open StpBox (Fl)
open BoxEx (Lat fk)
open ExpGain (ex)
open ExpSwap (Bd)
open BoxAsm (Rd)
open RhoNum (Em Ph)

open TwistGap (V3)
open EnNum (J)
open TreeExp (cp T4)
open NearQuad (four)
open ExchFirst (Ub)
open ExchNum (Gc)
open PtVec (Er)
open BoxEx (Rc F0)
open UVRec (to_sub of_cert nn_add)

section
variable (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
include a0 b0 in
theorem hu' (Kt dn j : Nat) (eK : Kt = dn + j) (d e K0 M ε θ δ : Q)
  (hK : Bd M K0) (T : T4 M ε Kt) (hd : ratR.mul e d = ex Kt K0) (θ0 : ratO.le ratR.zero θ) (δ0 : ratO.le ratR.zero δ)
  (hMa : ratO.le (KerPt.Ma a b L P K0) M) (hD : ratO.le (cN ratR dn) (KerPt.Ma a b L P K0)) (h2 : ratO.le (ratR.mul θ (ratR.add ratR.one (ratR.add ε ε))) (ratR.mul δ (cN ratR (2 ^ dn))))
  (nl m : Nat) (s t : Nat → Nat) (n : Q) (k0 : Nat) (d0 : ratO.le ratR.zero d) (e0 : ratO.le ratR.zero e)
  (hθ : ∀ x y, ratO.le (Vp nl m a b s t L P k0 d e Kt x y) (ratR.mul θ (ex Kt (ratR.add (KerPt.Ma a b L P K0) (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y))))))
  (hz : ∀ x y : Cp nl m, ratO.le ratR.zero (ratR.add (KerPt.Ma a b L P K0) (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y)))) (hr : ratO.le (CutWt.rb (k0 * 4)) δ) (x y : Cp nl m) :
    ratO.le (ratR.add (Vp nl m a b s t L P k0 d e Kt x y) (ratR.neg (kc nl m a b n s t L P (cN ratR dn) (Vp nl m a b s t L P k0 d e Kt) x y)))
      (ratR.mul δ (ratR.mul (ratR.mul e d) (ex Kt (ratR.add (TrunStep.Mx (ratR.add a a) (ratR.add b b) L P) (TrunStep.Mx (ratR.add a a) (ratR.add b b) L P))))) := by
  subst eK
  exact CutSize.hu a b L P a0 b0 dn j d e K0 M ε θ δ hK T hd θ0 δ0 hMa hD h2 nl m s t n k0 d0 e0 hθ hz hr x y
end

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (s1 j1 r1 : Q) (s0 : ratO.le ratR.zero s1) (j10 : ratO.le ratR.zero j1) (jn : ratR.add j1 j1 ≠ ratR.zero)
  (hj1 : ratR.mul j1 s1 = ratR.one) (hs1 : ratO.le (ratR.mul (cN ratR (Pb (cu (q + 1)) m).length) r1) s1) (η : Q) (η0 : ratO.le ratR.zero η)
  (hη : ratO.le (ratR.mul (cN ratR (Nf q * Nf q)) s1) (ratR.mul η η))
variable (a b : Q) (s t : Nat → Nat) (L : List Nat) (k0 : Nat) (dn jd : Nat) (K0 : Q) (N9 d9 : Nat) (Z : Lat (m + m + 3 + m) m a b (cN ratR k0) s t L) (an : a ≠ ratR.zero) (bn : b ≠ ratR.zero) (nn : cN ratR k0 ≠ ratR.zero)
  (r σ p1 : Q) (r0 : ratO.le ratR.zero r) (σ0 : ratO.le ratR.zero σ) (p0 : ratO.le ratR.zero p1) (hr : ratO.le (cN ratR dn) (ratR.mul a (ratR.mul r r))) (hσ : ratO.le (ratR.add (cN ratR dn) (cN ratR dn)) (ratR.mul (cN ratR k0) (ratR.mul σ σ)))
  (hp : ratO.le (cN ratR dn) (ratR.mul b (ratR.mul p1 p1)))
  (hr1 : ratO.le (ratR.mul (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1)) r1)
  (Ng : Nat) (N0 : ratR.mul (cN ratR Ng) (cN ratR Ng) ≠ ratR.zero) (δ1 : Q) (δ10 : ratO.le ratR.zero δ1) (hδ1 : ratO.le (cN ratR 4) (ratR.mul (ratR.mul (cN ratR Ng) (cN ratR Ng)) (ratR.mul δ1 δ1)))
  (β' : Q) (β0 : ratO.le ratR.zero β') (i Ms : Nat) (hN : i < Ms) (hc : ratO.le (Hh m r σ) β') (hM : ratO.le (ratR.add (Rd η σ δ1) (ratR.mul (cN ratR Ms) (Rh m r σ))) β')
variable (d e : Q) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one) (d0 : ratO.le ratR.zero d) (e0 : ratO.le ratR.zero e)
  (hL : ∀ l, l ∈ L → l < m + m + 3 + m) (hP : ∀ p, p ∈ Pb (cu (q + 1)) m → GaugeAct.Cl (m + m + 3 + m) s t p)
  (E Dd : Nat) (hq : ∀ f, Pd Dd f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 Dd) (e1 : Dx m a b L (Pb (cu (q + 1)) m) k0 (N9 + (d9 + 1)) ≤ E) (e2 : (m + m + 3 + m) * (D0 a b L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) * 2) ≤ E)
  (Mm : Nat) (hE : Mm + 11 + 12 * D0 a b L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) ≤ E) (hD : (Mm + 2) + 3 * E + 9 ≤ Dd) (T : GaugeFix.Tree (m + 1) m s t) (pp ww : Nat) (ow1 : 1 ≤ ww) (θ2 : Q) (hθ2 : ratR.mul (cN ratR ww) θ2 = ratR.one)
  (u2 Mz : Nat) (hu2 : u2 + 1 = 4 * (ww * ww)) (hMz : Mz + 7 = (u2 + 1) * (12 * (u2 + 1))) (hMD : Mz + 7 + 4 ≤ Dd) (Sz : Nat) (hS : ratO.le (TrunStep.Mx (ratR.add a a) (ratR.add b b) L (Pb (cu (q + 1)) m)) (cN ratR Sz)) (h16 : 16 * Sz ≤ ww * ww) (w16 : 16 ≤ ww * ww)
  (ie : Q) (ie0 : ratO.le ratR.zero ie) (hie : ratR.mul (Em a b L (Pb (cu (q + 1)) m) N9 d9) ie = ratR.one)
  (H : ∀ i, i < m → Lf (s i) (t i) i) (hd : ratR.mul (MomSize.pw ratR (I ratR w1 l1 (ps2 k0)) m) d = ratR.one) (m1 : 1 ≤ m)
  (hs : ∀ l, l < m + m + 3 + m → s l < m + 1) (ht : ∀ l, l < m + m + 3 + m → t l < m + 1)
  (wp : ∀ z, ratO.le ratR.zero (prw ratR (wn w1 (m + m + 3 + m)) (wn w1 m) z))
  (δ : Q) (δ0 : ratO.le ratR.zero δ)
  (i2 : Nat) (hN2 : i + i2 + 1 = FormPow.ix (pp + 2))
  (hδ : ratO.le (ratR.mul (ratR.mul (ratR.add (cN ratR (i + 1)) (cN ratR (i + 1))) δ) (ratR.mul (ratR.mul d d) (cN ratR (Ph (m + m + 3 + m) m Mz ^ 4)))) ratR.one)
  (j : Q) (j0 : ratO.le ratR.zero j) (hj : ratR.mul e j = ratR.one)

variable (εt : Q) (hεt : ratO.le ratR.zero εt)
variable (ia i' : Q) (ia0 : ratO.le ratR.zero ia) (in0 : ratO.le ratR.zero i') (ha : ratR.mul ia a = ratR.one) (hn : ratR.mul i' (cN ratR k0) = ratR.one)
  (iv : V3 Q → Q) (lh : Q) (hi : ∀ v, ratR.mul (CayLink.sv ratR v) (iv v) = ratR.one) (i0 : ∀ v, ratO.le ratR.zero (iv v)) (hl : ratR.add lh lh = ratR.one)
  (rs τ : Q) (rs0 : ratO.le ratR.zero rs) (rr1 : ratO.le (ratR.add rs rs) ratR.one) (τ0 : ratO.le ratR.zero τ) (τ1 : ratO.le (ratR.add τ τ) ratR.one)
  (hτ : ratO.le (ratR.mul (ratR.add β' (ratR.add rs rs)) (ratR.add β' (ratR.add rs rs))) (ratR.mul (cN ratR 4) τ))
  (θl ϑ : Q) (θl0 : ratO.le ratR.zero θl) (ϑ0 : ratO.le ratR.zero ϑ) (hϑ : ratR.mul ϑ θl = ratR.one)
  (hθl : ratO.le (ratR.mul θl (ratR.mul (cp εt (J m k0 + 2)) (ex (N9 + (d9 + 1)) (LoBox.B6 (J m k0) τ)))) ratR.one)
-- the errors
variable (ε : Q) (ε0 : ratO.le ratR.zero ε) (h1 : ratO.le (Er ratR a b (cN ratR k0) L (Pb (cu (q + 1)) m) (tl m (fun i => i)) β' (ratR.mul β' β') β' (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1)) ε)
  (h2 : ratO.le (Er ratR a b (cN ratR k0) L (Pb (cu (q + 1)) m) (tl m (fun i => i)) (ratR.add β' (ratR.add rs rs)) (ratR.add (ratR.add (ratR.mul β' β') (ratR.add (ratR.mul rs rs) (ratR.mul rs rs))) (ratR.mul β' (ratR.add rs rs))) (ratR.add β' (ratR.add rs rs)) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1)) ε)
  (ε' Gm : Q) (hG : ratO.le ratR.zero Gm) (hε : ratO.le ratR.zero ε')
  (h3 : ExchUni.Th (ratR.add (KerPt.Ma a b L (Pb (cu (q + 1)) m) K0) (ratR.add (ratR.add (F0 m a b (cN ratR k0) L (Pb (cu (q + 1)) m)) (F0 m a b (cN ratR k0) L (Pb (cu (q + 1)) m))) (four ε))) ε' (N9 + (d9 + 1)))
  (tw : ExchEnd.T2 (ratR.add (ratR.add (F0 m a b (cN ratR k0) L (Pb (cu (q + 1)) m)) (F0 m a b (cN ratR k0) L (Pb (cu (q + 1)) m))) Gm) ε' (N9 + (d9 + 1)))
-- the cell and the number of steps
variable (σb : Q) (c00 : ratO.le ratR.zero (Rd η σ δ1)) (cβ : ratO.le (Rd η σ δ1) β') (c2 : ratO.le (ratR.mul (ratR.add (Rd η σ δ1) (Rd η σ δ1)) (ratR.add (Rd η σ δ1) (Rd η σ δ1))) (ratR.add ratR.one ratR.one)) (σb0 : ratO.le ratR.zero σb)
  (ub1 : ratO.le (Ub ratR a b (cN ratR k0) L (Pb (cu (q + 1)) m) (tl m (fun i => i)) (ratR.add (ratR.add (Rd η σ δ1) (Rd η σ δ1)) (ratR.add (Rd η σ δ1) (Rd η σ δ1)))) (ratR.mul a (ratR.mul σb σb)))
  (ub2 : ratO.le (Ub ratR a b (cN ratR k0) L (Pb (cu (q + 1)) m) (tl m (fun i => i)) (ratR.add (ratR.add (Rd η σ δ1) (Rd η σ δ1)) (ratR.add (Rd η σ δ1) (Rd η σ δ1)))) (ratR.mul (cN ratR k0) (ratR.mul σb σb)))
  (bx : ratO.le (PathSize.Bx ratR m σb) (ratR.add rs rs)) (bh : ratO.le (PathSize.Bh ratR m σb) (ratR.add rs rs))
  (κ κ' κ1 κ1' A1 : Q) (q0 : ratO.le ratR.zero κ) (q0' : ratO.le ratR.zero κ') (qe : ratR.mul κ κ' = ratR.one) (q1 : ratO.le ratR.zero κ1) (q1' : ratO.le ratR.zero κ1') (qe1 : ratR.mul κ1 κ1' = ratR.one)
  (hi1 : 1 ≤ i) (A10 : ratO.le ratR.zero A1) (hA1 : ratO.le (Ub ratR a b (cN ratR k0) L (Pb (cu (q + 1)) m) (tl m (fun i => i)) (ratR.add (ratR.add (Rd η σ δ1) (Rd η σ δ1)) (ratR.add (Rd η σ δ1) (Rd η σ δ1)))) (ratR.mul (cN ratR i) (FormSwap.tw ratR A1)))
  (hGm : ratO.le (Gc a b (cN ratR k0) L (Pb (cu (q + 1)) m) (tl m (fun i => i)) κ κ' κ1 κ1' (Ub ratR a b (cN ratR k0) L (Pb (cu (q + 1)) m) (tl m (fun i => i)) (ratR.add (ratR.add (Rd η σ δ1) (Rd η σ δ1)) (ratR.add (Rd η σ δ1) (Rd η σ δ1)))) A1 β' rs) Gm)

variable (hJ : ratO.le (cN ratR (J m k0)) K0) (T4a : T4 (KerPt.Ma a b L (Pb (cu (q + 1)) m) K0) εt (N9 + (d9 + 1))) (hed : ratR.mul e d = ex (N9 + (d9 + 1)) K0)
  (hdn : N9 + (d9 + 1) = dn + jd) (hDM : ratO.le (cN ratR dn) (KerPt.Ma a b L (Pb (cu (q + 1)) m) K0)) (hr4 : ratO.le (CutWt.rb (k0 * 4)) δ)
  (hδ2 : ratO.le (ratR.mul (cp εt (J m k0 + 1)) (ratR.add ratR.one (ratR.add εt εt))) (ratR.mul δ (cN ratR (2 ^ dn))))
  (ρ00 : ratO.le ratR.zero (Rc m a b (cN ratR k0) L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) rs β' ε ε' ϑ κ κ' κ1 κ1' (Ub ratR a b (cN ratR k0) L (Pb (cu (q + 1)) m) (tl m (fun i => i)) (ratR.add (ratR.add (Rd η σ δ1) (Rd η σ δ1)) (ratR.add (Rd η σ δ1) (Rd η σ δ1)))) A1 i))

set_option maxHeartbeats 4000000 in
include hV s0 j10 jn hj1 hs1 η0 hη Z an bn nn r0 σ0 p0 hr hσ hp hr1 N0 δ10 hδ1 β0 hN hc hM w0 w11 d0 e0 hL hP hq hx e1 e2 hE hD T ow1 hθ2 hu2 hMz hMD hS h16 w16 ie0 hie H hd m1 hs ht wp δ0 hN2 hδ j0 hj ia0 in0 ha hn hi i0 hl rs0 rr1 τ0 τ1 hτ θl0 ϑ0 hϑ hθl ε0 h1 h2 hG hε h3 tw c00 cβ c2 σb0 ub1 ub2 bx bh q0 q0' qe q1 q1' qe1 hi1 A10 hA1 hGm hεt hJ T4a hed hdn hDM hr4 hδ2 ρ00 in
/-- **the loss of the slice of the box, under conditions on numbers only** -/
theorem one : ratO.le (ratR.mul (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) w1 l1) (i + i2 + 1)) (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) w1 l1) (i + i2 + 1)))
    (ratR.mul (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (pe ratR (cp εt (J m k0 + 1)) (i + 1)) (pe ratR (cp εt (J m k0 + 1)) (i + 1))) (Rc m a b (cN ratR k0) L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) rs β' ε ε' ϑ κ κ' κ1 κ1' (Ub ratR a b (cN ratR k0) L (Pb (cu (q + 1)) m) (tl m (fun i => i)) (ratR.add (ratR.add (Rd η σ δ1) (Rd η σ δ1)) (ratR.add (Rd η σ δ1) (Rd η σ δ1)))) A1 i)))
      (cN ratR (GridKey.sz (GridKey.sz (Ng + Ng + 1) 4) 3 + 1))) (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) w1 l1) (i + i2 + 1 + (i + i2 + 1) + 1))) := by
  have K1 := EnNum.k0_nn m k0 K0 hJ
  have K2 := EnNum.k0_ma a b L (Pb (cu (q + 1)) m) Z.a0 Z.b0 K0
  have M0' := ratO.le_trans _ _ _ K1 K2
  have ED : E ≤ Dd := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E Dd ED f hf)
  have Vn := HalfCut.vp_nn (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1)) Z.a0 Z.b0 d0 e0
  have hw := EnNum.ar_M (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) hL hP k0 Z.a0 Z.b0 K0 hJ
  have hz := EnNum.z_bd (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) hL hP k0 Z.a0 Z.b0 K0 hJ
  have hth := EnNum.v_th (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) hL hP k0 Z.a0 Z.b0 K0 hJ (N9 + (d9 + 1)) d e εt hεt T4a hed
  have c1 := TreeExp.cp_nn εt hεt (J m k0 + 1)
  have hP4 : ratO.le ratR.zero (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ σ0 (nn_add ratR ratO _ _ σ0 (nn_add ratR ratO _ _ σ0 σ0))) p0
  exact BoxCut.loss q m hV s1 j1 r1 s0 j10 jn hj1 hs1 η η0 hη a b s t L k0 (cN ratR dn) (KerPt.Ma a b L (Pb (cu (q + 1)) m) K0) N9 d9 Z an bn nn r σ p1 r0 σ0 p0 hr hσ hp hr1 Ng N0 δ1 δ10 hδ1 β' (Rc m a b (cN ratR k0) L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) rs β' ε ε' ϑ κ κ' κ1 κ1' (Ub ratR a b (cN ratR k0) L (Pb (cu (q + 1)) m) (tl m (fun i => i)) (ratR.add (ratR.add (Rd η σ δ1) (Rd η σ δ1)) (ratR.add (Rd η σ δ1) (Rd η σ δ1)))) A1 i) β0 ρ00 i Ms hN hc hM
    d e w1 l1 w0 w11 d0 e0 hL hP E Dd hq hx e1 e2 Mm hE hD T pp ww ow1 θ2 hθ2 u2 Mz hu2 hMz hMD Sz hS h16 w16 ie ie0 hie H hd m1 hs ht wp (cp εt (J m k0 + 1)) c1 hth (KerPt.Ma a b L (Pb (cu (q + 1)) m) K0) hz
    (fun B hB fP => BoxBase.hb (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) (cN ratR dn) k0 (N9 + d9) d e hL hP Z (KerPt.Ma a b L (Pb (cu (q + 1)) m) K0) εt K0 M0' hεt ⟨K1, K2⟩ hw hz (EnNum.ar_ma (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) hL hP Z.a0 Z.b0 K0) T4a hed Vn ia i' ia0 in0 ha hn
      (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) hP4 iv lh hi i0 hl rs β' τ rs0 rr1 β0 τ1 hτ (EnNum.b3_ma m a b L (Pb (cu (q + 1)) m) k0 Z.a0 Z.b0 K0 hJ τ τ0 τ1) (EnNum.b6_ma m a b L (Pb (cu (q + 1)) m) k0 Z.a0 Z.b0 K0 hJ τ τ0 τ1) θl ϑ θl0 ϑ0 hϑ hθl ε ε0 h1 h2 ε' Gm hG hε h3 tw
      (Rd η σ δ1) σb c00 cβ c2 σb0 ub1 ub2 bx bh κ κ' κ1 κ1' A1 q0 q0' qe q1 q1' qe1 i hi1 A10 hA1 hGm w1 l1 E hqE e1 e2 wp B hB fP)
    δ δ0 (hu' a b L (Pb (cu (q + 1)) m) Z.a0 Z.b0 (N9 + (d9 + 1)) dn jd hdn d e K0 (KerPt.Ma a b L (Pb (cu (q + 1)) m) K0) εt (cp εt (J m k0 + 1)) δ ⟨K1, K2⟩ T4a hed c1 δ0 (ratO.le_refl _) hDM hδ2 (m + m + 3 + m) m s t (cN ratR k0) k0 d0 e0 hth (fun x y => (hz x y).1) hr4)
    i2 hN2 hδ j j0 hj
end

end BoxOne
#print axioms BoxOne.hu'
#print axioms BoxOne.one
