/-
  ym/BoxCut — T45, CL1-b3 (Band0, region of BandP, step 47m-14d): the loss of the slice of the box, with a condition on the cut which does not contain the number of steps.
    loss     **TG(N)² ≤ 4 θ^(2 i + 2) ρ₀ (((2 Ng + 1)^4)^3 + 1) TG(2 N + 1)**, N + 1 = 2^(p+2), for the kernel of the slice, if 2 (i + 1) δ d² Φ⁴ ≤ 1
  This is BoxAsm.loss with the half of the trace from ym/RhoNum: the lower bound of the trace is no longer a hypothesis, and the energy of the cut may be chosen before the number of steps.
  HB, the exchange over one good base (ym/BoxEx.box), and the conditions on numbers are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.BoxAsm
import ym.RhoNum

namespace BoxCut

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

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (s1 j1 r1 : Q) (s0 : ratO.le ratR.zero s1) (j10 : ratO.le ratR.zero j1) (jn : ratR.add j1 j1 ≠ ratR.zero)
  (hj1 : ratR.mul j1 s1 = ratR.one) (hs1 : ratO.le (ratR.mul (cN ratR (Pb (cu (q + 1)) m).length) r1) s1) (η : Q) (η0 : ratO.le ratR.zero η)
  (hη : ratO.le (ratR.mul (cN ratR (Nf q * Nf q)) s1) (ratR.mul η η))
variable (a b : Q) (s t : Nat → Nat) (L : List Nat) (k0 : Nat) (D Ma : Q) (N9 d9 : Nat) (Z : Lat (m + m + 3 + m) m a b (cN ratR k0) s t L) (an : a ≠ ratR.zero) (bn : b ≠ ratR.zero) (nn : cN ratR k0 ≠ ratR.zero)
  (r σ p1 : Q) (r0 : ratO.le ratR.zero r) (σ0 : ratO.le ratR.zero σ) (p0 : ratO.le ratR.zero p1) (hr : ratO.le D (ratR.mul a (ratR.mul r r))) (hσ : ratO.le (ratR.add D D) (ratR.mul (cN ratR k0) (ratR.mul σ σ)))
  (hp : ratO.le D (ratR.mul b (ratR.mul p1 p1)))
  (hr1 : ratO.le (ratR.mul (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1)) r1)
  (Ng : Nat) (N0 : ratR.mul (cN ratR Ng) (cN ratR Ng) ≠ ratR.zero) (δ1 : Q) (δ10 : ratO.le ratR.zero δ1) (hδ1 : ratO.le (cN ratR 4) (ratR.mul (ratR.mul (cN ratR Ng) (cN ratR Ng)) (ratR.mul δ1 δ1)))
  (β' ρ0 : Q) (β0 : ratO.le ratR.zero β') (ρ00 : ratO.le ratR.zero ρ0) (i M : Nat) (hN : i < M) (hc : ratO.le (Hh m r σ) β') (hM : ratO.le (ratR.add (Rd η σ δ1) (ratR.mul (cN ratR M) (Rh m r σ))) β')
variable (d e : Q) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one) (d0 : ratO.le ratR.zero d) (e0 : ratO.le ratR.zero e)
  (hL : ∀ l, l ∈ L → l < m + m + 3 + m) (hP : ∀ p, p ∈ Pb (cu (q + 1)) m → GaugeAct.Cl (m + m + 3 + m) s t p)
  (E Dd : Nat) (hq : ∀ f, Pd Dd f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 Dd) (e1 : Dx m a b L (Pb (cu (q + 1)) m) k0 (N9 + (d9 + 1)) ≤ E) (e2 : (m + m + 3 + m) * (D0 a b L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) * 2) ≤ E)
  (Mm : Nat) (hE : Mm + 11 + 12 * D0 a b L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) ≤ E) (hD : (Mm + 2) + 3 * E + 9 ≤ Dd) (T : GaugeFix.Tree (m + 1) m s t) (pp ww : Nat) (ow1 : 1 ≤ ww) (θ2 : Q) (hθ2 : ratR.mul (cN ratR ww) θ2 = ratR.one)
  (u2 Mz : Nat) (hu2 : u2 + 1 = 4 * (ww * ww)) (hMz : Mz + 7 = (u2 + 1) * (12 * (u2 + 1))) (hMD : Mz + 7 + 4 ≤ Dd) (Sz : Nat) (hS : ratO.le (TrunStep.Mx (ratR.add a a) (ratR.add b b) L (Pb (cu (q + 1)) m)) (cN ratR Sz)) (h16 : 16 * Sz ≤ ww * ww) (w16 : 16 ≤ ww * ww)
  (ie : Q) (ie0 : ratO.le ratR.zero ie) (hie : ratR.mul (Em a b L (Pb (cu (q + 1)) m) N9 d9) ie = ratR.one)
  (H : ∀ i, i < m → Lf (s i) (t i) i) (hd : ratR.mul (MomSize.pw ratR (I ratR w1 l1 (ps2 k0)) m) d = ratR.one) (m1 : 1 ≤ m)
  (hs : ∀ l, l < m + m + 3 + m → s l < m + 1) (ht : ∀ l, l < m + m + 3 + m → t l < m + 1)
  (wp : ∀ z, ratO.le ratR.zero (prw ratR (wn w1 (m + m + 3 + m)) (wn w1 m) z))
  (θ : Q) (θ0 : ratO.le ratR.zero θ)
  (hθ : ∀ x y, ratO.le (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1)) x y)
    (ratR.mul θ (ex (N9 + (d9 + 1)) (ratR.add Ma (ratR.neg (E0 (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) (tl m (fun i => i)) x y))))))
  (M0 : Q) (hB0 : ∀ x y, Bd M0 (ratR.add Ma (ratR.neg (E0 (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) (tl m (fun i => i)) x y))))
  (HB : ∀ B : Cf ratR (m + m + 3 + m), (∀ i, i ∈ tl m (fun i => i) → vl ratR (m + m + 3 + m) B i = qo ratR) →
    Fl ratR ratO (vl ratR (m + m + 3 + m) B) (Pb (cu (q + 1)) m) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) →
    OwBox.Hb (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) D Ma (N9 + (d9 + 1)) (prw ratR (wn w1 (m + m + 3 + m)) (wn w1 m)) (prl (ln l1 (m + m + 3 + m)) (ln l1 m))
      (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1))) i β' (Rd η σ δ1) ρ0 B)
  (δ : Q) (δ0 : ratO.le ratR.zero δ)
  (hU : ∀ x y, ratO.le (ratR.add (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1)) x y)
    (ratR.neg (kc (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) D (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1))) x y))) (ratR.mul δ (ratR.mul (ratR.mul e d) (Em a b L (Pb (cu (q + 1)) m) N9 d9))))
  (i2 : Nat) (hN2 : i + i2 + 1 = FormPow.ix (pp + 2))
  (hδ : ratO.le (ratR.mul (ratR.mul (ratR.add (cN ratR (i + 1)) (cN ratR (i + 1))) δ) (ratR.mul (ratR.mul d d) (cN ratR (Ph (m + m + 3 + m) m Mz ^ 4)))) ratR.one)
  (j : Q) (j0 : ratO.le ratR.zero j) (hj : ratR.mul e j = ratR.one)

include hV s0 j10 jn hj1 hs1 η0 hη Z an bn nn r0 σ0 p0 hr hσ hp hr1 N0 δ10 hδ1 β0 ρ00 hN hc hM w0 w11 d0 e0 hL hP hq hx e1 e2 hE hD T ow1 hθ2 hu2 hMz hMD hS h16 w16 ie0 hie H hd m1 hs ht wp θ0 hθ hB0 HB δ0 hU hN2 hδ j0 hj in
/-- **the loss of the slice of the box** -/
theorem loss : ratO.le (ratR.mul (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) w1 l1) (i + i2 + 1)) (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) w1 l1) (i + i2 + 1)))
    (ratR.mul (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (pe ratR θ (i + 1)) (pe ratR θ (i + 1))) ρ0))
      (cN ratR (GridKey.sz (GridKey.sz (Ng + Ng + 1) 4) 3 + 1))) (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) w1 l1) (i + i2 + 1 + (i + i2 + 1) + 1))) := by
  have Vn := HalfCut.vp_nn (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1)) Z.a0 Z.b0 d0 e0
  have O := BoxAsm.ow q m hV s1 j1 r1 s0 j10 jn hj1 hs1 η η0 hη a b (cN ratR k0) s t L D Ma (N9 + (d9 + 1)) Z an bn nn r σ p1 r0 σ0 p0 hr hσ hp hr1 Ng N0 δ1 δ10 hδ1 β' ρ0 β0 ρ00 i M hN hc hM
    (prw ratR (wn w1 (m + m + 3 + m)) (wn w1 m)) (prl (ln l1 (m + m + 3 + m)) (ln l1 m)) (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1))) (fun _ _ _ _ => rfl) Vn wp θ θ0 hθ M0 hB0 HB
    (prl (ln l1 (m + m + 3 + m)) (ln l1 m))
  have ED : E ≤ Dd := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E Dd ED f hf)
  have e3 : 12 * D0 a b L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  have sl := RhoNum.slice (m + m) 3 m a b s t L (Pb (cu (q + 1)) m) N9 d9 w1 l1 hL hP Z.a0 Z.b0 w0 w11 E Dd hq hx Mm hE e2 hD T pp ww ow1 θ2 hθ2 u2 Mz hu2 hMz hMD Sz hS h16 w16 ie ie0 hie
  have g := CutOne.loss (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1)) w1 l1 Z.a0 Z.b0 w0 w11 d0 e0 hL hP E hqE e1 e2 Z.hm H hd m1 hs ht wp (Em a b L (Pb (cu (q + 1)) m) N9 d9)
    (RhoNum.em_up (m + m) 3 m a b L (Pb (cu (q + 1)) m) N9 d9 Z.a0 Z.b0) (RhoNum.em_nn a b L (Pb (cu (q + 1)) m) N9 d9 Z.a0 Z.b0) e3
    (kc (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) D (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1)))) δ δ0 hU i i2 (FormPow.ix pp) (FormPow.ix pp) pp (LossBox.ix1 pp) (Nat.succ.inj hN2) (RhoNum.Rh (Ph (m + m + 3 + m) m Mz) ie) (RhoNum.rh_nn _ ie ie0) sl.2 sl.1
    (by
      rw [RhoNum.er (Ph (m + m + 3 + m) m Mz) (Em a b L (Pb (cu (q + 1)) m) N9 d9) ie hie]
      exact hδ) j j0 hj
    (fun x y => by
      cases StepCut.kc_c (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) D (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1))) x y with
      | inl e =>
        rw [e]
        exact ratO.le_refl _
      | inr e =>
        rw [e.2]
        exact Vn x y)
    (fun x y => by
      cases StepCut.kc_c (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) D (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e (N9 + (d9 + 1))) x y with
      | inl e =>
        rw [e]
        exact Vn x y
      | inr e =>
        rw [e.2]
        exact ratO.le_refl _)
    (FlatCel.Cs q m b (cN ratR k0) D Ng (prl (ln l1 (m + m + 3 + m)) (ln l1 m))) (FlatCel.sums q m b (cN ratR k0) D Ng _) _
    (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (TreeKer.pe_nn θ θ0 _) (TreeKer.pe_nn θ θ0 _)) ρ00) O
  exact ratO.le_trans _ _ _ g (R2aAbs.leq ratR ratO _ _ (congrArg (fun z : Nat => ratR.mul (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (pe ratR θ (i + 1)) (pe ratR θ (i + 1))) ρ0)) (cN ratR z))
    (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) (N9 + (d9 + 1)) w1 l1) (i + i2 + 1 + (i + i2 + 1) + 1))) (FlatCel.num q m b (cN ratR k0) D Ng (prl (ln l1 (m + m + 3 + m)) (ln l1 m)))))
end

end BoxCut
#print axioms BoxCut.loss
