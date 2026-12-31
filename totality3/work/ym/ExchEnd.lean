/-
  ym/ExchEnd — T45, CL1-b3 (Band0, region of BandP, step 47m-12d): the factors at the first and at the last time of the exchange.
  ym/ExchTwo.exch has the truncated exponential of F + the last term of the path on both sides, at the time 0 and at the time N + 1.
    two      ex(a) ≤ (1 + 2 ε) ex(k) ex(b) if a ≤ k + b, for all orders from some N₀ on
    fin      the factor of the last time is ≥ 1 and is cancelled
    exch2    **V₁^N(y,z) V₁^N(o,z₀) ≤ (Π c) (1 + 2 ε') ex(G) V₂^N(o,z) V₂^N(y,z₀)** if (term at 0) ≤ (term at N + 1) + G
    gT       **the term at the time N + 1: κ |g| ≤ κ² A(h_N, h_N) + D(v, v)**, v the difference of the two last points
  By ym/BoxCls.last A(h_N, h_N) ≤ A(δ, δ)/(2 N), so with κ of the size √N the last term is small although the last points are not near each other.
  Lean 4 core only, no axioms.
-/
import ym.ExchTwo
import ym.ActLim
import ym.B3Box

namespace ExchEnd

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

theorem pos1 (x : Q) (h : ratO.le ratR.one x) : YMChain.Pos ratR ratO x := by
  refine ⟨ratO.le_trans _ _ _ (GaussPos.one_nn ratR ratO) h, fun e => ?_⟩
  rw [e] at h
  exact ExpRat.one_ne (ratO.le_antisymm _ _ h (GaussPos.one_nn ratR ratO))

/-- **one truncated exponential against two** -/
theorem two (M ε : Q) (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) : ∃ N0, ∀ j a k b, Bd M a → Bd M k → Bd M b →
    ratO.le a (ratR.add k b) → ratO.le (ex (N0 + j) a) (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (ratR.mul (ex (N0 + j) k) (ex (N0 + j) b))) := by
  obtain ⟨N0, h⟩ := ExpSwap.three M ε hM hε hε0
  refine ⟨N0, fun j a k b ha hk hb l => ?_⟩
  have z : Bd M ratR.zero := ⟨ratO.le_refl _, hM⟩
  have q := h j a ratR.zero ratR.zero k b ratR.zero ratR.zero ha z z hk hb z z (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ l) (by lib_ring))
  have e1 := ActLim.ex_one_le ratR.zero (ratO.le_refl _) (N0 + j)
  have p := pos1 _ (ExpSwap.ge1 _ _ e1 e1)
  refine B3Box.cancelN ratR ratO _ _ _ p ?_
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ q) ?_
  generalize ex (N0 + j) ratR.zero = x1
  generalize ex (N0 + j) a = x2
  generalize ex (N0 + j) k = x3
  generalize ex (N0 + j) b = x4
  lib_ring

/-- one truncated exponential against two at the order N -/
def T2 (M ε : Q) (N : Nat) : Prop := ∀ a k b, Bd M a → Bd M k → Bd M b → ratO.le a (ratR.add k b) →
  ratO.le (ex N a) (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (ratR.mul (ex N k) (ex N b)))

/-- the factor of the last time is cancelled -/
theorem fin (x y p e0 eT c g : Q) (y0 : ratO.le ratR.zero y) (p0 : ratO.le ratR.zero p) (hT : ratO.le ratR.one eT) (h : ratO.le (ratR.mul x eT) (ratR.mul p (ratR.mul e0 y)))
    (h0 : ratO.le e0 (ratR.mul c (ratR.mul g eT))) : ratO.le x (ratR.mul (ratR.mul p (ratR.mul c g)) y) := by
  refine B3Box.cancelN ratR ratO _ _ _ (pos1 _ hT) ?_
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ p0 y0) (to_sub ratR ratO _ _ h0))) (by lib_ring)

section
variable (nl m : Nat) (X : Nat → H4 Q) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)
variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n) (uX : ∀ l, qn ratR (X l) = ratR.one)
  (ia i' : Q) (ia0 : ratO.le ratR.zero ia) (in0 : ratO.le ratR.zero i') (ha : ratR.mul ia a = ratR.one) (hn : ratR.mul i' n = ratR.one)
  (hL : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m) (cL : ∀ l, l < nl → l ∈ L) (hT : ∀ i, i < m → i ∈ L ∧ i ∈ Tr) (H : ∀ i, i < m → Lf (s i) (t i) i)


include a0 b0 n0 in
/-- **the term at the last time** -/
theorem gT {S : Type} (ι : S → Pt Q) (N : Nat) (h : Nat → Vc Q (dm nl m)) (hT0 : h (N + 1) = ze ratR _) (κ : Q) (z z0 : S) :
    ab ratR ratO (ratR.mul κ (gt nl m X a b n s t L P Tr ι h (N + 1) z z0)) (ratR.add (ratR.mul (ratR.mul κ κ) (Af ratR nl m X a b n s t L P Tr (h N) (h N)))
      (Df ratR nl m X a b n s t L P Tr (VecSol.ad ratR _ (VecSol.ad ratR _ (ph nl m (ι z)) (VecSol.ng ratR _ (ph nl m (ι z0)))) (ze ratR _))
        (VecSol.ad ratR _ (VecSol.ad ratR _ (ph nl m (ι z)) (VecSol.ng ratR _ (ph nl m (ι z0)))) (ze ratR _)))) := by
  have bA := BoxPt.lA ratR nl m X a b n s t L P Tr
  have bD := BoxPt.lD ratR nl m X a b n s t L P Tr
  have bC := BoxPt.lC ratR nl m X a b s t L P
  unfold gt
  rw [hT0]
  generalize VecSol.ad ratR _ (VecSol.ad ratR _ (ph nl m (ι z)) (VecSol.ng ratR _ (ph nl m (ι z0)))) (ze ratR _) = v
  have c := GenLast.cs ratO bA bD bC (BoxPt.qf0 ratR ratO nl m X a b n s t L P Tr a0 b0 n0) κ (h N) v
  have d0 : Df ratR nl m X a b n s t L P Tr (ze ratR _) v = ratR.zero := by
    rw [bD.bi.sy]
    exact bD.zr v
  have e : ratR.mul κ (GenLast.ft (Af ratR nl m X a b n s t L P Tr) (Cf ratR nl m X a b s t L P) (Df ratR nl m X a b n s t L P Tr) h (N + 1) v) =
      ratR.neg (ratR.mul κ (FormSwap.tw ratR (Cf ratR nl m X a b s t L P (h N) v))) := by
    show ratR.mul κ (ratR.neg (FormSwap.tw ratR (ratR.add (Cf ratR nl m X a b s t L P (h N) v) (Df ratR nl m X a b n s t L P Tr (h (N + 1)) v)))) = _
    rw [hT0, d0]
    generalize Cf ratR nl m X a b s t L P (h N) v = x1
    unfold FormSwap.tw
    lib_ring
  rw [e]
  exact LinBd.ab_ng ratR ratO _ _ c

variable (p : Q) (p0 : ratO.le ratR.zero p) (fP : Fl ratR ratO X P p)
  (iv : V3 Q → Q) (l : Q) (hi : ∀ v, ratR.mul (sv ratR v) (iv v) = ratR.one) (i0 : ∀ v, ratO.le ratR.zero (iv v)) (hl : ratR.add l l = ratR.one)
  {S : Type} (ι : S → Pt Q) (ui : ∀ x, Un ratR (ι x)) (T : S → Pt Q → S) (hTs : ∀ x r, Un ratR r → PtVec.Ot ratR nl m r → Pe (ι (T x r)) (shf ratR (ι x) r)) (xt : ∀ x x', Pe (ι x) (ι x') → x = x')
  (r β' : Q) (r0 : ratO.le ratR.zero r) (r1 : ratO.le (ratR.add r r) ratR.one) (β0 : ratO.le ratR.zero β')
  (ε : Q) (ε0 : ratO.le ratR.zero ε) (h1 : ratO.le (Er ratR a b n L P Tr β' (ratR.mul β' β') β' p) ε)
  (h2 : ratO.le (Er ratR a b n L P Tr (ratR.add β' (ratR.add r r)) (ratR.add (ratR.add (ratR.mul β' β') (ratR.add (ratR.mul r r) (ratR.mul r r))) (ratR.mul β' (ratR.add r r))) (ratR.add β' (ratR.add r r)) p) ε)


include a0 b0 n0 uX ia0 in0 ha hn hL cL hT H p0 fP hi i0 hl ui hTs xt r0 r1 β0 ε0 h1 h2 in
/-- **the first points of two paths exchanged, with one number** -/
theorem exch2 (Ma M0 ε' Gm F : Q) (hG : ratO.le ratR.zero Gm) (hM : ratO.le ratR.zero M0) (hε : ratO.le ratR.zero ε') (F0 : ratO.le ratR.zero F)
    (hF : ∀ h : Nat → Vc Q (dm nl m), (∀ t0, ExchUni.S1 ratR ratO (dm nl m) (h t0)) → ∀ t0 x x', ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') F)
    (hB : ∀ x y, Bd M0 (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι x) (ι y))))) (Kt : Nat) (h3 : ExchUni.Th (ratR.add M0 (ratR.add (ratR.add F F) (four ε))) ε' Kt)
    (tw : T2 (ratR.add (ratR.add F F) Gm) ε' Kt) :
    ∀ N (w : S → Q) (ls : List S) (V1 V2 : S → S → Q) (P1 P2 : Nat → S → Prop) (θ ϑ : Q),
      (∀ z, ratO.le ratR.zero (w z)) → (∀ x y, ratO.le ratR.zero (V1 x y)) → (∀ x y, ratO.le ratR.zero (V2 x y)) → ratO.le ratR.zero θ → ratO.le ratR.zero ϑ → ratR.mul ϑ θ = ratR.one →
      Cu nl m X a b n s t L P Tr ι β' Ma Kt V1 P1 → Cu nl m X a b n s t L P Tr ι β' Ma Kt V1 P2 → ReachSwap.Rch ratR V1 P1 → ReachSwap.Rch ratR V1 P2 →
      ExchTwo.Lo nl m X a b n s t L P Tr iv l ι r β' Ma θ Kt V2 → ExchTwo.Iv2 nl m T w ls V2 →
      ∀ (y o : S) (δ : Vc Q (dm nl m)) (σ : Q), Pe (ι o) (shf ratR (ι y) (rp ratR nl m iv l δ)) → ratO.le ratR.zero σ →
      ratO.le (Af ratR nl m X a b n s t L P Tr δ δ) (ratR.mul a (ratR.mul σ σ)) → ratO.le (Af ratR nl m X a b n s t L P Tr δ δ) (ratR.mul n (ratR.mul σ σ)) →
      ratO.le (PathSize.Bx ratR m σ) (ratR.add r r) → ratO.le (PathSize.Bh ratR m σ) (ratR.add r r) → (∀ v, PlaqMove.Nb ratR ratO (hc ratR nl m δ v) (ratR.add r r)) → P1 0 y → P2 0 o →
      ∃ h : Nat → Vc Q (dm nl m), h 0 = δ ∧ (∀ k, h (N + 1 + k) = ze ratR _) ∧
        (∀ k j, k + j + 1 = N → E3 ratR (Af ratR nl m X a b n s t L P Tr) (Cf ratR nl m X a b s t L P) (Df ratR nl m X a b n s t L P Tr) (h k) (h (k + 1)) (h (k + 2))) ∧
        ratO.le (ratR.mul (cN ratR N) (FormSwap.tw ratR (Af ratR nl m X a b n s t L P Tr (h N) (h N)))) (Af ratR nl m X a b n s t L P Tr δ δ) ∧
        (∀ t0 x x', ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') F) ∧
        ∀ z z0 G, Bd Gm G → ratO.le (gt nl m X a b n s t L P Tr ι h 0 y o) (ratR.add (gt nl m X a b n s t L P Tr ι h (N + 1) z z0) G) →
          ratO.le (ratR.mul (pow ratR w V1 ls N y z) (pow ratR w V1 ls N o z0))
            (ratR.mul (ratR.mul (EndSwap.pc ratR (fun _ => ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex Kt (four ε))) (ratR.mul ϑ ϑ)) 0 N) (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex Kt G)))
              (ratR.mul (pow ratR w V2 ls N o z) (pow ratR w V2 ls N y z0))) := by
  have ec := ExchTwo.exch nl m X a b n s t L P Tr a0 b0 n0 uX ia i' ia0 in0 ha hn hL cL hT H p p0 fP iv l hi i0 hl ι ui T hTs xt r β' r0 r1 β0 ε ε0 h1 h2 Ma M0 ε' F hM hε F0 hF hB Kt h3
  have F2 := nn_add ratR ratO _ _ F0 F0
  refine fun N w ls V1 V2 P1 P2 θ ϑ w0 V10 V20 θ0 ϑ0 hθ c1 c2 q1 q2 lo i2 y o δ σ ho σ0 w1 w2 bx bh hd py po => ?_
  have ec := ec N w ls V1 V2 P1 P2 θ ϑ w0 V10 V20 θ0 ϑ0 hθ
  obtain ⟨h, e0, ez, E, la, g, K⟩ := ec c1 c2 q1 q2 lo i2 y o δ σ ho σ0 w1 w2 bx bh hd py po
  refine ⟨h, e0, ez, E, la, g, fun z z0 G hGm hG0 => ?_⟩
  have fb : ∀ t0 x x', ratO.le ratR.zero (ratR.add F (gt nl m X a b n s t L P Tr ι h t0 x x')) ∧ Bd (ratR.add (ratR.add F F) Gm) (ratR.add F (gt nl m X a b n s t L P Tr ι h t0 x x')) := fun t0 x x' => by
    have u : ratO.le ratR.zero (ratR.add F (gt nl m X a b n s t L P Tr ι h t0 x x')) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (g t0 x x').2) (by lib_ring)
    exact ⟨u, u, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ hG (to_sub ratR ratO _ _ (g t0 x x').1)) (by lib_ring)⟩
  have f4 : ratO.le ratR.zero (four ε) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ ε0 ε0) (nn_add ratR ratO _ _ ε0 ε0)
  have cc : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex Kt (four ε))) (ratR.mul ϑ ϑ)) :=
    ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (nn_add ratR ratO _ _ hε hε)) (ex_nn _ _ f4)) (ratO.mul_nonneg _ _ ϑ0 ϑ0)
  have pn := PathShift.pow_nn ratR ratO w V2 ls w0 V20 N
  refine fin _ _ _ _ _ _ _ (ratO.mul_nonneg _ _ (pn o z) (pn y z0)) (EndSwap.pc_nn ratR ratO _ (fun _ => cc) N 0) (ActLim.ex_one_le _ (fb (N + 1) z z0).1 _) (K z z0) ?_
  refine tw _ _ _ (fb 0 y o).2 ⟨hGm.1, ratO.le_trans _ _ _ hGm.2 (of_cert ratR ratO _ _ _ F2 (by lib_ring))⟩ (fb (N + 1) z z0).2 (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hG0) (by lib_ring))
end

end ExchEnd
#print axioms ExchEnd.pos1
#print axioms ExchEnd.two
#print axioms ExchEnd.fin
#print axioms ExchEnd.gT
#print axioms ExchEnd.exch2
