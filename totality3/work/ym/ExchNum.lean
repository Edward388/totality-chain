/-
  ym/ExchNum — T45, CL1-b3 (Band0, region of BandP, step 47m-12f): the exchange of the first points with an explicit constant.
  The bounds of the terms at the two ends (ym/ExchFirst.g0, ym/ExchEnd.gT) are put into ym/ExchEnd.exch2.  With κ κ' = 1, κ₁ κ₁' = 1, A(δ, δ) ≤ A₀, A₀ ≤ 2 N A₁ and
  the points y, o, z, z₀ near 1 (coordinates ≤ β)
    G = 3 κ A₀ + κ' Ub(β² + 2 r² + 2 β r + β²) + κ₁ A₁ + κ₁' Ub(2 β),    Ub(c) = M (4 c)² + n |T| c²
    exch3    **V₁^N(y,z) V₁^N(o,z₀) ≤ ((1 + 2 ε') ex(4 ε) ϑ²)^(N+1) (1 + 2 ε') ex(G) V₂^N(o,z) V₂^N(y,z₀)**
  The first two terms are small since the difference of the coordinates of a product is of second order, the last two since A₁ is A₀/(2 N): N has to be larger than
  the square of the largest action between two points.
  Lean 4 core only, no axioms.
-/
import ym.ExchFirst

namespace ExchNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn)
open GaussSum CellLoss CubeMono
open NearQuad (four)
open RadMom (ab ab_nn)
open ExpSwap (Bd)
open ExpGain (ex ex_nn)
open GenSwap (E3)
open VecSol (Vc ze)
open BoxPt (dm hc xc Af Cf Df)
open CayLink (sv)
open TreeWt (Lf)
open SU2Char (cN)
open PtVec (Pt ph En Er Nr shf)
open StpBox (Un Pe rp up Sh gt Fl)
open ExchUni (Cu S1)

open ExchFirst (Ub Uc t3)

/-- a number from a bound of a multiple -/
theorem dv (κ κ' x A B : Q) (h' : ratO.le ratR.zero κ') (e : ratR.mul κ κ' = ratR.one) (h : ab ratR ratO (ratR.mul κ x) (ratR.add (ratR.mul (ratR.mul κ κ) A) B)) :
    ab ratR ratO x (ratR.add (ratR.mul κ A) (ratR.mul κ' B)) := by
  have p : ∀ y, ratO.le (ratR.mul κ y) (ratR.add (ratR.mul (ratR.mul κ κ) A) B) → ratO.le y (ratR.add (ratR.mul κ A) (ratR.mul κ' B)) := fun y hy => by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ h' (to_sub ratR ratO _ _ hy)) ?_
    refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.mul κ κ') (ratR.mul κ A)) (ratR.mul κ' B)) (ratR.neg (ratR.mul (ratR.mul κ κ') y))) ?_ (by lib_ring)
    rw [e]
    lib_ring
  refine ⟨p x h.1, p (ratR.neg x) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) h.2)⟩
  lib_ring

/-- the last point has a small form -/
theorem a1 (N : Nat) (hN : 1 ≤ N) (x A0 A1 : Q) (h : ratO.le (ratR.mul (cN ratR N) (FormSwap.tw ratR x)) A0) (g : ratO.le A0 (ratR.mul (cN ratR N) (FormSwap.tw ratR A1))) : ratO.le x A1 := by
  cases N with
  | zero => exact absurd hN (Nat.not_succ_le_zero 0)
  | succ N =>
    have o1 := GaussPos.one_nn ratR ratO
    have p : ratO.le ratR.one (ratR.add (cN ratR (N + 1)) (cN ratR (N + 1))) := by
      have c := ExchUni.cn0 ratR ratO o1 N
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c c) o1) ?_
      show ratR.add (ratR.add (ratR.add ratR.one (cN ratR N)) (ratR.add ratR.one (cN ratR N))) (ratR.neg ratR.one) = _
      lib_ring
    refine B3Box.cancelN ratR ratO _ _ _ (ExchEnd.pos1 _ p) ?_
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (ratO.le_trans _ _ _ h g)) ?_
    unfold FormSwap.tw
    lib_ring

section
variable (nl m : Nat) (X : Nat → H4 Q) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)
variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n) (uX : ∀ l, qn ratR (X l) = ratR.one)
  (ia i' : Q) (ia0 : ratO.le ratR.zero ia) (in0 : ratO.le ratR.zero i') (ha : ratR.mul ia a = ratR.one) (hn : ratR.mul i' n = ratR.one)
  (hL : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m) (cL : ∀ l, l < nl → l ∈ L) (hT : ∀ i, i < m → i ∈ L ∧ i ∈ Tr) (H : ∀ i, i < m → Lf (s i) (t i) i)


/-- the constant of the two ends -/
def Gc (κ κ' κ1 κ1' A0 A1 β r : Q) : Q := ratR.add (ratR.add (ratR.mul κ (t3 ratR A0)) (ratR.mul κ' (Ub ratR a b n L P Tr (Uc ratR β r))))
  (ratR.add (ratR.mul κ1 A1) (ratR.mul κ1' (Ub ratR a b n L P Tr (ratR.add β β))))

theorem ub_nn (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n) (c : Q) : ratO.le ratR.zero (Ub ratR a b n L P Tr c) := by
  have o1 := GaussPos.one_nn ratR ratO
  have cn := ExchUni.cn0 ratR ratO o1
  have s := TwistGap.sq0 ratR ratO
  exact nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 (cn _)) (ratO.mul_nonneg _ _ b0 (nn_add ratR ratO _ _ (cn _) (cn _)))) (s _))
    (ratO.mul_nonneg _ _ n0 (ratO.mul_nonneg _ _ (cn _) (s c)))

include a0 b0 n0 uX in
/-- the form at the difference of two near points -/
theorem dd (β : Q) (β0 : ratO.le ratR.zero β) (z z0 : Pt Q) (hz : Nr ratR ratO nl m β z) (hz0 : Nr ratR ratO nl m β z0) :
    ratO.le (Df ratR nl m X a b n s t L P Tr (ExchFirst.Du ratR nl m z z0 (ze ratR _)) (ExchFirst.Du ratR nl m z z0 (ze ratR _))) (Ub ratR a b n L P Tr (ratR.add β β)) := by
  have rt := PolyLoss.rtQ
  have k : ∀ g o : H4 Q, CurlMove.Sm ratR ratO β g → CurlMove.Sm ratR ratO β o → PlaqMove.Nb ratR ratO (SheetSum.qa ratR (SheetSum.qa ratR (ShiftNear.im ratR g) (SheetSum.qg ratR (ShiftNear.im ratR o))) (FixBase.z0 ratR)) (ratR.add β β) := fun g o hg ho => by
    rw [StepZero.qa_z]
    exact PlaqMove.nb_add ratR ratO rt _ _ _ _ (ShiftNear.im_nb ratR ratO β g hg.nb) (BaseNear.nb_qg ratR ratO _ _ (ShiftNear.im_nb ratR ratO β o ho.nb))
  refine (ExchFirst.up ratR ratO nl m X a b n s t L P Tr a0 b0 n0 rt uX _ _ (nn_add ratR ratO _ _ β0 β0) (fun i => ?_) (fun v => ?_)).2
  · unfold ExchFirst.Du
    rw [BoxPt.xc_ad, BoxPt.xc_ad, BoxPt.xc_ng, BoxPt.xc_ze, PtVec.xc_ph ratR nl m z hz.o, PtVec.xc_ph ratR nl m z0 hz0.o]
    exact k _ _ (hz.g i) (hz0.g i)
  · have e1 : hc ratR nl m (ExchFirst.Du ratR nl m z z0 (ze ratR _)) v = SheetSum.qa ratR (SheetSum.qa ratR (hc ratR nl m (ph nl m z) v) (SheetSum.qg ratR (hc ratR nl m (ph nl m z0) v))) (hc ratR nl m (ze ratR _) v) := by
      unfold ExchFirst.Du
      show BoxPt.pv ratR _ (VecSol.ad ratR _ (VecSol.ad ratR _ _ (VecSol.ng ratR _ _)) _) (nl + v) = _
      rw [BoxPt.pv_ad, BoxPt.pv_ad, BoxPt.pv_ng]
      rfl
    rw [e1, ExchTwo.hc_ze, PtVec.hc_ph ratR nl m z hz.o, PtVec.hc_ph ratR nl m z0 hz0.o]
    exact k _ _ (hz.h v) (hz0.h v)

variable (p : Q) (p0 : ratO.le ratR.zero p) (fP : Fl ratR ratO X P p)
  (iv : V3 Q → Q) (l : Q) (hi : ∀ v, ratR.mul (sv ratR v) (iv v) = ratR.one) (i0 : ∀ v, ratO.le ratR.zero (iv v)) (hl : ratR.add l l = ratR.one)
  {S : Type} (ι : S → Pt Q) (ui : ∀ x, Un ratR (ι x)) (T : S → Pt Q → S) (hTs : ∀ x r, Un ratR r → PtVec.Ot ratR nl m r → Pe (ι (T x r)) (shf ratR (ι x) r)) (xt : ∀ x x', Pe (ι x) (ι x') → x = x')
  (r β' : Q) (r0 : ratO.le ratR.zero r) (r1 : ratO.le (ratR.add r r) ratR.one) (β0 : ratO.le ratR.zero β')
  (ε : Q) (ε0 : ratO.le ratR.zero ε) (h1 : ratO.le (Er ratR a b n L P Tr β' (ratR.mul β' β') β' p) ε)
  (h2 : ratO.le (Er ratR a b n L P Tr (ratR.add β' (ratR.add r r)) (ratR.add (ratR.add (ratR.mul β' β') (ratR.add (ratR.mul r r) (ratR.mul r r))) (ratR.mul β' (ratR.add r r))) (ratR.add β' (ratR.add r r)) p) ε)


include a0 b0 n0 uX ia0 in0 ha hn hL cL hT H p0 fP hi i0 hl ui hTs xt r0 r1 β0 ε0 h1 h2 in
/-- **the first points of two paths exchanged, with an explicit constant** -/
theorem exch3 (Ma M0 ε' Gm F : Q) (hG : ratO.le ratR.zero Gm) (hM : ratO.le ratR.zero M0) (hε : ratO.le ratR.zero ε') (F0 : ratO.le ratR.zero F)
    (hF : ∀ h : Nat → Vc Q (dm nl m), (∀ t0, ExchUni.S1 ratR ratO (dm nl m) (h t0)) → ∀ t0 x x', ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') F)
    (hB : ∀ x y, Bd M0 (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι x) (ι y))))) (Kt : Nat) (h3 : ExchUni.Th (ratR.add M0 (ratR.add (ratR.add F F) (four ε))) ε' Kt)
    (tw : ExchEnd.T2 (ratR.add (ratR.add F F) Gm) ε' Kt) :
    ∀ N (w : S → Q) (ls : List S) (V1 V2 : S → S → Q) (P1 P2 : Nat → S → Prop) (θ ϑ : Q),
      (∀ z, ratO.le ratR.zero (w z)) → (∀ x y, ratO.le ratR.zero (V1 x y)) → (∀ x y, ratO.le ratR.zero (V2 x y)) → ratO.le ratR.zero θ → ratO.le ratR.zero ϑ → ratR.mul ϑ θ = ratR.one →
      Cu nl m X a b n s t L P Tr ι β' Ma Kt V1 P1 → Cu nl m X a b n s t L P Tr ι β' Ma Kt V1 P2 → ReachSwap.Rch ratR V1 P1 → ReachSwap.Rch ratR V1 P2 →
      ExchTwo.Lo nl m X a b n s t L P Tr iv l ι r β' Ma θ Kt V2 → ExchTwo.Iv2 nl m T w ls V2 →
      ∀ (y o : S) (δ : Vc Q (dm nl m)) (σ : Q), Pe (ι o) (shf ratR (ι y) (rp ratR nl m iv l δ)) → ratO.le ratR.zero σ →
      ratO.le (Af ratR nl m X a b n s t L P Tr δ δ) (ratR.mul a (ratR.mul σ σ)) → ratO.le (Af ratR nl m X a b n s t L P Tr δ δ) (ratR.mul n (ratR.mul σ σ)) →
      ratO.le (PathSize.Bx ratR m σ) (ratR.add r r) → ratO.le (PathSize.Bh ratR m σ) (ratR.add r r) → (∀ v, PlaqMove.Nb ratR ratO (hc ratR nl m δ v) (ratR.add r r)) → P1 0 y → P2 0 o →
      Nr ratR ratO nl m β' (ι y) → Nr ratR ratO nl m β' (ι o) →
      ∀ κ κ' κ1 κ1' A0 A1 : Q, ratO.le ratR.zero κ → ratO.le ratR.zero κ' → ratR.mul κ κ' = ratR.one → ratO.le ratR.zero κ1 → ratO.le ratR.zero κ1' → ratR.mul κ1 κ1' = ratR.one →
      1 ≤ N → ratO.le (Af ratR nl m X a b n s t L P Tr δ δ) A0 → ratO.le ratR.zero A0 → ratO.le ratR.zero A1 → ratO.le A0 (ratR.mul (cN ratR N) (FormSwap.tw ratR A1)) →
      ratO.le (Gc a b n L P Tr κ κ' κ1 κ1' A0 A1 β' r) Gm →
      ∀ z z0, Nr ratR ratO nl m β' (ι z) → Nr ratR ratO nl m β' (ι z0) →
        ratO.le (ratR.mul (pow ratR w V1 ls N y z) (pow ratR w V1 ls N o z0))
          (ratR.mul (ratR.mul (EndSwap.pc ratR (fun _ => ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex Kt (four ε))) (ratR.mul ϑ ϑ)) 0 N) (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex Kt (Gc a b n L P Tr κ κ' κ1 κ1' A0 A1 β' r))))
            (ratR.mul (pow ratR w V2 ls N o z) (pow ratR w V2 ls N y z0))) := by
  have ec := ExchEnd.exch2 nl m X a b n s t L P Tr a0 b0 n0 uX ia i' ia0 in0 ha hn hL cL hT H p p0 fP iv l hi i0 hl ι ui T hTs xt r β' r0 r1 β0 ε ε0 h1 h2 Ma M0 ε' Gm F hG hM hε F0 hF hB Kt h3 tw
  refine fun N w ls V1 V2 P1 P2 θ ϑ w0 V10 V20 θ0 ϑ0 hθ c1 c2 q1 q2 lo i2 y o δ σ ho σ0 w1 w2 bx bh hd py po ny no κ κ' κ1 κ1' A0 A1 k0 k0' ke k1 k1' ke1 hN hA0 A00 A10 hA1 hGm z z0 nz nz0 => ?_
  obtain ⟨h, e0, ez, E, la, _, K⟩ := ec N w ls V1 V2 P1 P2 θ ϑ w0 V10 V20 θ0 ϑ0 hθ c1 c2 q1 q2 lo i2 y o δ σ ho σ0 w1 w2 bx bh hd py po
  have rt := PolyLoss.rtQ
  have o1 := GaussPos.one_nn ratR ratO
  have T0 : h (N + 1) = ze ratR _ := ez 0
  have shd : Sh ratR ratO nl m r (h 0) := by
    obtain ⟨h', e0', _, _, _, sh', _⟩ := ExchTwo.small nl m X a b n s t L P Tr a0 b0 n0 uX ia i' ia0 in0 ha hn hL cL hT H N δ r σ r0 r1 σ0 w1 w2 bx bh (fun v _ => hd v)
    have q := sh' 0
    rw [e0'] at q
    rw [e0]
    exact q
  have ho' : Pe (ι o) (shf ratR (ι y) (rp ratR nl m iv l (h 0))) := by
    rw [e0]
    exact ho
  have f := ExchFirst.g0 ratR ratO nl m X a b n s t L P Tr a0 b0 n0 rt uX iv l hi i0 hl ia i' ia0 in0 ha hn hL cL hT H ExpRat.one_ne ExchTwo.invQ' o1 N h E T0 β' r β0 r0 (ι y) (ι o) ny no shd ho' κ
  have f' : ab ratR ratO (gt nl m X a b n s t L P Tr ι h 0 y o) _ := dv κ κ' _ _ _ k0' ke f
  have g := dv κ1 κ1' _ _ _ k1' ke1 (ExchEnd.gT nl m X a b n s t L P Tr a0 b0 n0 ι N h T0 κ1 z z0)
  have d := dd nl m X a b n s t L P Tr a0 b0 n0 uX β' β0 (ι z) (ι z0) nz nz0
  have al := a1 N hN _ _ _ (ratO.le_trans _ _ _ la hA0) hA1
  have hA0' := hA0
  rw [← e0] at hA0'
  have ub := ub_nn a b n L P Tr a0 b0 n0
  have t30 : ratO.le ratR.zero (t3 ratR A0) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ A00 A00) A00
  refine K z z0 (Gc a b n L P Tr κ κ' κ1 κ1' A0 A1 β' r) ⟨nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ k0 t30) (ratO.mul_nonneg _ _ k0' (ub _)))
    (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ k1 A10) (ratO.mul_nonneg _ _ k1' (ub _))), hGm⟩ ?_
  have x1 := ratO.mul_nonneg _ _ k0 (to_sub ratR ratO _ _ hA0')
  have x2 := ratO.mul_nonneg _ _ k1 (to_sub ratR ratO _ _ al)
  have x3 := ratO.mul_nonneg _ _ k1' (to_sub ratR ratO _ _ d)
  have x4 := to_sub ratR ratO _ _ f'.1
  have x5 := to_sub ratR ratO _ _ g.2
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ x1 x1) x1) (nn_add ratR ratO _ _ x2 x3)) (nn_add ratR ratO _ _ x4 x5)) ?_
  unfold Gc t3 ExchFirst.Du
  generalize gt nl m X a b n s t L P Tr ι h 0 y o = z1
  generalize gt nl m X a b n s t L P Tr ι h (N + 1) z z0 = z2
  generalize Af ratR nl m X a b n s t L P Tr (h 0) (h 0) = z3
  generalize Af ratR nl m X a b n s t L P Tr (h N) (h N) = z4
  generalize Ub ratR a b n L P Tr (Uc ratR β' r) = z5
  generalize Ub ratR a b n L P Tr (ratR.add β' β') = z6
  lib_ring
end

end ExchNum
#print axioms ExchNum.dv
#print axioms ExchNum.a1
#print axioms ExchNum.ub_nn
#print axioms ExchNum.dd
#print axioms ExchNum.exch3
