/-
  ym/ExchTwo — T45, CL1-b3 (Band0, region of BandP, step 47m-12c): the first points of two paths of the lattice are exchanged along a classical path.
  y and o are two points with o = y u(δ), u(δ) the unit quaternions with the coordinates δ (every pair of points without a quotient near − 1 is of this form,
  ym/StpBox.up_on).  The classical path from δ to 0 moves the first path from y to o and the second one from o to y, and does not move the last points.
    small    all points of the path satisfy the size conditions of ym/ExchUni, from the size of δ alone (ym/PathSize)
    ends     the shifts at the first and at the last time
    exch     **V₁^N(y,z) V₁^N(o,z₀) E(N+1) ≤ (Π c) E(0) V₂^N(o,z) V₂^N(y,z₀)**, for any F and any order K_t chosen before the base, N, the kernels and the points; E(t) is the
             truncated exponential of F + the last term of the path at the time t
  Hypotheses which are not shown here for the box: that V₁ is 0 or the truncated weight of a pair of near points (Cu), that its paths stay in P₁, P₂ (Rch), that
  V₂ is at least θ times the weight at the shifted pairs (Lo), and that the sums are invariant (iv2).
  Lean 4 core only, no axioms.
-/
import ym.ExchUni

namespace ExchTwo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn)
open RectStokes (qm_one)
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
open PathShift (Rt)

section
variable {R : Type} (K : DetChain.CRing R)
theorem pe_sy (u v : Pt R) (h : Pe u v) : Pe v u := ⟨fun i => (h.h i).symm, fun i => (h.g i).symm⟩
theorem pe_tr (u v w : Pt R) (h : Pe u v) (g : Pe v w) : Pe u w := ⟨fun i => (h.h i).trans (g.h i), fun i => (h.g i).trans (g.g i)⟩
theorem pe_sh (u v r : Pt R) (h : Pe u v) : Pe (shf K u r) (shf K v r) := ⟨fun i => congrArg (fun q => TwistGap.qm K q (r.h i)) (h.h i), fun i => congrArg (fun q => TwistGap.qm K q (r.g i)) (h.g i)⟩

variable (nl m : Nat) (iv : V3 R → R) (l : R) (hi : ∀ v, K.mul (sv K v) (iv v) = K.one)

theorem hc_ze (v : Nat) : hc K nl m (ze K _) v = FixBase.z0 K := BoxPt.pv_ze K _ _
theorem hc_ng (u : Vc R (dm nl m)) (v : Nat) : hc K nl m (VecSol.ng K _ u) v = SheetSum.qg K (hc K nl m u v) := BoxPt.pv_ng K _ _ _

include hi in
theorem rp_un (δ : Vc R (dm nl m)) : Un K (rp K nl m iv l δ) := ⟨fun _ => StpBox.up_un K iv l hi _, fun _ => StpBox.up_un K iv l hi _⟩

include hi in
theorem rp_ot (δ : Vc R (dm nl m)) : PtVec.Ot K nl m (rp K nl m iv l δ) := ⟨fun v g => by
    show up K iv l (hc K nl m δ v) = SheetSum.qo K
    rw [PathSize.hc_o K nl m δ v g]
    exact StpBox.up_z K iv l hi, fun i g => by
    show up K iv l (xc K nl m δ i) = SheetSum.qo K
    rw [PathSize.xc_o K nl m δ i g]
    exact StpBox.up_z K iv l hi⟩

include hi in
/-- the shift back -/
theorem sh_back (u : Pt R) (δ : Vc R (dm nl m)) : Pe (shf K (shf K u (rp K nl m iv l δ)) (rp K nl m iv l (VecSol.ng K _ δ))) u :=
  ⟨fun i => by
    show TwistGap.qm K (TwistGap.qm K (u.h i) (up K iv l (hc K nl m δ i))) (up K iv l (hc K nl m (VecSol.ng K _ δ) i)) = u.h i
    rw [hc_ng]
    exact StpBox.back K iv l hi _ _, fun i => by
    show TwistGap.qm K (TwistGap.qm K (u.g i) (up K iv l (xc K nl m δ i))) (up K iv l (xc K nl m (VecSol.ng K _ δ) i)) = u.g i
    rw [BoxPt.xc_ng]
    exact StpBox.back K iv l hi _ _⟩

include hi in
/-- no shift -/
theorem sh_ze (u : Pt R) : Pe (shf K u (rp K nl m iv l (ze K _))) u :=
  ⟨fun i => by
    show TwistGap.qm K (u.h i) (up K iv l (hc K nl m (ze K _) i)) = u.h i
    rw [hc_ze, StpBox.up_z K iv l hi, qm_one], fun i => by
    show TwistGap.qm K (u.g i) (up K iv l (xc K nl m (ze K _) i)) = u.g i
    rw [BoxPt.xc_ze, StpBox.up_z K iv l hi, qm_one]⟩
include hi in
theorem sh_nz (u : Pt R) : Pe (shf K u (rp K nl m iv l (VecSol.ng K _ (ze K _)))) u :=
  ⟨fun i => by
    show TwistGap.qm K (u.h i) (up K iv l (hc K nl m (VecSol.ng K _ (ze K _)) i)) = u.h i
    rw [hc_ng, hc_ze, BoxPt.z_ng, StpBox.up_z K iv l hi, qm_one], fun i => by
    show TwistGap.qm K (u.g i) (up K iv l (xc K nl m (VecSol.ng K _ (ze K _)) i)) = u.g i
    rw [BoxPt.xc_ng, BoxPt.xc_ze, BoxPt.z_ng, StpBox.up_z K iv l hi, qm_one]⟩
end

section
variable (nl m : Nat) (X : Nat → H4 Q) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)
variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n) (uX : ∀ l, qn ratR (X l) = ratR.one)
  (ia i' : Q) (ia0 : ratO.le ratR.zero ia) (in0 : ratO.le ratR.zero i') (ha : ratR.mul ia a = ratR.one) (hn : ratR.mul i' n = ratR.one)
  (hL : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m) (cL : ∀ l, l < nl → l ∈ L) (hT : ∀ i, i < m → i ∈ L ∧ i ∈ Tr) (H : ∀ i, i < m → Lf (s i) (t i) i)

theorem invQ' (a : Q) (h : a ≠ ratR.zero) : ∃ c, ratR.mul a c = ratR.one := ⟨invQ a, LibRat.mul_invQ a h⟩

include a0 b0 n0 uX ia0 in0 ha hn hL cL hT H in
/-- **a classical path which is small at all times** -/
theorem small (N : Nat) (δ : Vc Q (dm nl m)) (r σ : Q) (r0 : ratO.le ratR.zero r) (r1 : ratO.le (ratR.add r r) ratR.one) (σ0 : ratO.le ratR.zero σ)
    (w1 : ratO.le (Af ratR nl m X a b n s t L P Tr δ δ) (ratR.mul a (ratR.mul σ σ))) (w2 : ratO.le (Af ratR nl m X a b n s t L P Tr δ δ) (ratR.mul n (ratR.mul σ σ)))
    (bx : ratO.le (PathSize.Bx ratR m σ) (ratR.add r r)) (bh : ratO.le (PathSize.Bh ratR m σ) (ratR.add r r)) (hd : ∀ v, PathShift.Rt ratR ratO → PlaqMove.Nb ratR ratO (hc ratR nl m δ v) (ratR.add r r)) :
    ∃ h : Nat → Vc Q (dm nl m), h 0 = δ ∧ (∀ k, h (N + 1 + k) = ze ratR _) ∧
      (∀ k j, k + j + 1 = N → E3 ratR (Af ratR nl m X a b n s t L P Tr) (Cf ratR nl m X a b s t L P) (Df ratR nl m X a b n s t L P Tr) (h k) (h (k + 1)) (h (k + 2))) ∧
      (∀ t0, S1 ratR ratO (dm nl m) (h t0)) ∧ (∀ t0, Sh ratR ratO nl m r (h t0)) ∧
      ratO.le (ratR.mul (cN ratR N) (FormSwap.tw ratR (Af ratR nl m X a b n s t L P Tr (h N) (h N)))) (Af ratR nl m X a b n s t L P Tr δ δ) := by
  have o1 := GaussPos.one_nn ratR ratO
  have rt := PolyLoss.rtQ
  have r2 := nn_add ratR ratO _ _ r0 r0
  obtain ⟨h, e0, ez, E⟩ := BoxPt.cls ratR ratO nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H ExpRat.one_ne invQ' N δ
  have hT0 : h (N + 1) = ze ratR _ := ez 0
  have w1' := w1
  have w2' := w2
  rw [← e0] at w1' w2'
  have sz := PathSize.size ratR ratO nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H ExpRat.one_ne invQ' o1 N h E hT0 σ σ0 w1' w2'
  have la := BoxCls.last ratR ratO nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H ExpRat.one_ne invQ' o1 N h E hT0
  rw [e0] at la
  have sh : ∀ t0, Sh ratR ratO nl m r (h t0) := fun t0 => by
    cases Nat.lt_or_ge t0 (N + 1) with
    | inr g =>
      obtain ⟨k, e⟩ := StpBox.le_ex _ _ g
      rw [e, ez k]
      exact ⟨fun v => by rw [hc_ze]; exact PathSize.nb_z ratR ratO _ r2, fun i => by rw [BoxPt.xc_ze]; exact PathSize.nb_z ratR ratO _ r2⟩
    | inl g =>
      obtain ⟨j, e⟩ := StpBox.le_ex _ _ (Nat.le_of_lt_succ g)
      refine ⟨fun v => ?_, fun i => CurlMove.nb_mono ratR ratO _ _ _ (sz.1 t0 j e.symm i) bx⟩
      cases t0 with
      | zero =>
        rw [e0]
        exact hd v rt
      | succ t0 => exact CurlMove.nb_mono ratR ratO _ _ _ (sz.2 t0 j ((show t0 + j + 1 = t0 + 1 + j by lib_nat).trans e.symm) v) bh
  exact ⟨h, e0, ez, E, fun t0 => ExchUni.co1 ratR ratO rt o1 nl m (h t0) _ r1 (sh t0).g (sh t0).h, sh, la⟩

variable (p : Q) (p0 : ratO.le ratR.zero p) (fP : Fl ratR ratO X P p)
  (iv : V3 Q → Q) (l : Q) (hi : ∀ v, ratR.mul (sv ratR v) (iv v) = ratR.one) (i0 : ∀ v, ratO.le ratR.zero (iv v)) (hl : ratR.add l l = ratR.one)
  {S : Type} (ι : S → Pt Q) (ui : ∀ x, Un ratR (ι x)) (T : S → Pt Q → S) (hTs : ∀ x r, Un ratR r → PtVec.Ot ratR nl m r → Pe (ι (T x r)) (shf ratR (ι x) r)) (xt : ∀ x x', Pe (ι x) (ι x') → x = x')
  (r β' : Q) (r0 : ratO.le ratR.zero r) (r1 : ratO.le (ratR.add r r) ratR.one) (β0 : ratO.le ratR.zero β')
  (ε : Q) (ε0 : ratO.le ratR.zero ε) (h1 : ratO.le (Er ratR a b n L P Tr β' (ratR.mul β' β') β' p) ε)
  (h2 : ratO.le (Er ratR a b n L P Tr (ratR.add β' (ratR.add r r)) (ratR.add (ratR.add (ratR.mul β' β') (ratR.add (ratR.mul r r) (ratR.mul r r))) (ratR.mul β' (ratR.add r r))) (ratR.add β' (ratR.add r r)) p) ε)

/-- a kernel which is at least θ times the truncated weight at the pairs near pairs of near points -/
def Lo (Ma θ : Q) (N : Nat) (V2 : S → S → Q) : Prop := ∀ x y x' y' δ δ', Nr ratR ratO nl m β' (ι x) → Nr ratR ratO nl m β' (ι y) → Sh ratR ratO nl m r δ → Sh ratR ratO nl m r δ' →
  Pe (ι x') (shf ratR (ι x) (rp ratR nl m iv l δ)) → Pe (ι y') (shf ratR (ι y) (rp ratR nl m iv l δ')) →
  ratO.le (ratR.mul θ (ex N (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι x') (ι y')))))) (V2 x' y')

/-- the sums are invariant under the shifts, for the products of the kernel with its powers -/
def Iv2 (w : S → Q) (ls : List S) (V2 : S → S → Q) : Prop := ∀ r, Un ratR r → PtVec.Ot ratR nl m r → ∀ k u v,
  I ratR w ls (fun z => ratR.mul (V2 u (T z r)) (pow ratR w V2 ls k (T z r) v)) = I ratR w ls (fun z => ratR.mul (V2 u z) (pow ratR w V2 ls k z v))

include a0 b0 n0 uX ia0 in0 ha hn hL cL hT H p0 fP hi i0 hl ui hTs xt r0 r1 β0 ε0 h1 h2 in
/-- **the first points of two paths exchanged** -/
theorem exch (Ma M0 ε' F : Q) (hM : ratO.le ratR.zero M0) (hε : ratO.le ratR.zero ε') (F0 : ratO.le ratR.zero F)
    (hF : ∀ h : Nat → Vc Q (dm nl m), (∀ t0, ExchUni.S1 ratR ratO (dm nl m) (h t0)) → ∀ t0 x x', ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') F)
    (hB : ∀ x y, Bd M0 (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι x) (ι y))))) (Kt : Nat) (h3 : ExchUni.Th (ratR.add M0 (ratR.add (ratR.add F F) (four ε))) ε' Kt) :
    ∀ N (w : S → Q) (ls : List S) (V1 V2 : S → S → Q) (P1 P2 : Nat → S → Prop) (θ ϑ : Q),
      (∀ z, ratO.le ratR.zero (w z)) → (∀ x y, ratO.le ratR.zero (V1 x y)) → (∀ x y, ratO.le ratR.zero (V2 x y)) → ratO.le ratR.zero θ → ratO.le ratR.zero ϑ → ratR.mul ϑ θ = ratR.one →
      Cu nl m X a b n s t L P Tr ι β' Ma Kt V1 P1 → Cu nl m X a b n s t L P Tr ι β' Ma Kt V1 P2 → ReachSwap.Rch ratR V1 P1 → ReachSwap.Rch ratR V1 P2 →
      Lo nl m X a b n s t L P Tr iv l ι r β' Ma θ Kt V2 → Iv2 nl m T w ls V2 →
      ∀ (y o : S) (δ : Vc Q (dm nl m)) (σ : Q), Pe (ι o) (shf ratR (ι y) (rp ratR nl m iv l δ)) → ratO.le ratR.zero σ →
      ratO.le (Af ratR nl m X a b n s t L P Tr δ δ) (ratR.mul a (ratR.mul σ σ)) → ratO.le (Af ratR nl m X a b n s t L P Tr δ δ) (ratR.mul n (ratR.mul σ σ)) →
      ratO.le (PathSize.Bx ratR m σ) (ratR.add r r) → ratO.le (PathSize.Bh ratR m σ) (ratR.add r r) → (∀ v, PlaqMove.Nb ratR ratO (hc ratR nl m δ v) (ratR.add r r)) → P1 0 y → P2 0 o →
      ∃ h : Nat → Vc Q (dm nl m), h 0 = δ ∧ (∀ k, h (N + 1 + k) = ze ratR _) ∧
        (∀ k j, k + j + 1 = N → E3 ratR (Af ratR nl m X a b n s t L P Tr) (Cf ratR nl m X a b s t L P) (Df ratR nl m X a b n s t L P Tr) (h k) (h (k + 1)) (h (k + 2))) ∧
        ratO.le (ratR.mul (cN ratR N) (FormSwap.tw ratR (Af ratR nl m X a b n s t L P Tr (h N) (h N)))) (Af ratR nl m X a b n s t L P Tr δ δ) ∧
        (∀ t0 x x', ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') F) ∧
        ∀ z z0, ratO.le (ratR.mul (ratR.mul (pow ratR w V1 ls N y z) (pow ratR w V1 ls N o z0)) (ex Kt (ratR.add F (gt nl m X a b n s t L P Tr ι h (N + 1) z z0))))
          (ratR.mul (EndSwap.pc ratR (fun _ => ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex Kt (four ε))) (ratR.mul ϑ ϑ)) 0 N)
            (ratR.mul (ex Kt (ratR.add F (gt nl m X a b n s t L P Tr ι h 0 y o))) (ratR.mul (pow ratR w V2 ls N o z) (pow ratR w V2 ls N y z0)))) := by
  have st := ExchUni.stpU nl m X a b n s t L P Tr a0 b0 n0 uX p p0 fP iv l hi i0 hl ι ui r β' r0 β0 ε ε0 h1 h2 Ma M0 ε' F hM hε F0 hF hB Kt h3
  refine fun N w ls V1 V2 P1 P2 θ ϑ w0 V10 V20 θ0 ϑ0 hθ c1 c2 q1 q2 lo i2 y o δ σ ho σ0 w1 w2 bx bh hd py po => ?_
  obtain ⟨h, e0, ez, E, s1, sh, la⟩ := small nl m X a b n s t L P Tr a0 b0 n0 uX ia i' ia0 in0 ha hn hL cL hT H N δ r σ r0 r1 σ0 w1 w2 bx bh (fun v _ => hd v)
  have uh := fun u => rp_un ratR nl m iv l hi u
  have oh := fun u => rp_ot ratR nl m iv l hi u
  have eα : ∀ t0 x, Pe (ι (T x (rp ratR nl m iv l (h t0)))) (shf ratR (ι x) (rp ratR nl m iv l (h t0))) := fun t0 x => hTs x _ (uh _) (oh _)
  have eβ : ∀ t0 x, Pe (ι (T x (rp ratR nl m iv l (VecSol.ng ratR _ (h t0))))) (shf ratR (ι x) (rp ratR nl m iv l (VecSol.ng ratR _ (h t0)))) := fun t0 x => hTs x _ (uh _) (oh _)
  obtain ⟨g, S⟩ := st N h E s1 sh (fun t0 x => T x (rp ratR nl m iv l (h t0))) (fun t0 x => T x (rp ratR nl m iv l (VecSol.ng ratR _ (h t0)))) eα eβ V1 V2 P1 P2 θ ϑ θ0 ϑ0 hθ V20 c1 c2
    (fun t0 x y w => lo x y _ _ _ _ w.1 w.2 (sh t0) (sh (t0 + 1)) (eα t0 x) (eα (t0 + 1) y))
    (fun t0 x y w => lo x y _ _ _ _ w.1 w.2 (StpBox.sh_ng ratR ratO nl m r _ (sh t0)) (StpBox.sh_ng ratR ratO nl m r _ (sh (t0 + 1))) (eβ t0 x) (eβ (t0 + 1) y))
  refine ⟨h, e0, ez, E, la, g, fun z z0 => ?_⟩
  have f4 : ratO.le ratR.zero (four ε) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ ε0 ε0) (nn_add ratR ratO _ _ ε0 ε0)
  have cc : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex Kt (four ε))) (ratR.mul ϑ ϑ)) :=
    ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (nn_add ratR ratO _ _ hε hε)) (ex_nn _ _ f4)) (ratO.mul_nonneg _ _ ϑ0 ϑ0)
  have E0 : ∀ t0 x x', ratO.le ratR.zero (ex Kt (ratR.add F (gt nl m X a b n s t L P Tr ι h t0 x x'))) := fun t0 x x' => ex_nn _ _ (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (g t0 x x').2) (by lib_ring))
  refine ReachSwap.starts ratR ratO w ls V1 V2 (fun t0 x => T x (rp ratR nl m iv l (h t0))) (fun t0 x => T x (rp ratR nl m iv l (VecSol.ng ratR _ (h t0))))
    (fun t0 x x' => ex Kt (ratR.add F (gt nl m X a b n s t L P Tr ι h t0 x x'))) _ P1 P2 N w0 V10 V20 (fun _ => cc) E0 S q1 q2
    (fun t0 k u v => i2 _ (uh _) (oh _) k u v) (fun t0 k u v => i2 _ (uh _) (oh _) k u v) y z o z0 py po ?_ ?_ ?_ ?_
  · refine xt _ _ (pe_tr _ _ _ (eα 0 y) ?_)
    rw [e0]
    exact pe_sy _ _ ho
  · refine xt _ _ (pe_tr _ _ _ (eβ 0 o) ?_)
    rw [e0]
    exact pe_tr _ _ _ (pe_sh ratR _ _ _ ho) (sh_back ratR nl m iv l hi (ι y) δ)
  · refine xt _ _ (pe_tr _ _ _ (eα (N + 1) z) ?_)
    rw [show h (N + 1) = ze ratR _ from ez 0]
    exact sh_ze ratR nl m iv l hi (ι z)
  · refine xt _ _ (pe_tr _ _ _ (eβ (N + 1) z0) ?_)
    rw [show h (N + 1) = ze ratR _ from ez 0]
    exact sh_nz ratR nl m iv l hi (ι z0)
end

end ExchTwo
#print axioms ExchTwo.pe_sy
#print axioms ExchTwo.pe_tr
#print axioms ExchTwo.pe_sh
#print axioms ExchTwo.hc_ze
#print axioms ExchTwo.hc_ng
#print axioms ExchTwo.rp_un
#print axioms ExchTwo.sh_back
#print axioms ExchTwo.sh_ze
#print axioms ExchTwo.sh_nz
#print axioms ExchTwo.invQ'
#print axioms ExchTwo.small
#print axioms ExchTwo.exch
#print axioms ExchTwo.rp_ot
