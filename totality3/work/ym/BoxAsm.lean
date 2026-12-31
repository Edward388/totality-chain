/-
  ym/BoxAsm — T45, CL1-b3 (Band0, region of BandP, step 47m-13g): the loss of the slice of the box from the exchange over one good base.
  The cells of ym/FlatCel, the exchange in the cells (ym/OwBox) and the half of the trace (ym/HalfCut) are put together.
    kc_le    the cut of a kernel below θ times another one
    ow       the exchange inequality in the cells for the cut of a kernel V ≤ θ exp(Ma − energy), from the inequality HB over every base with tree links 1 and small plaquettes
    loss     **TG(N)² ≤ 4 θ^(2 i + 2) ρ₀ (((2 Ng + 1)^4)^3 + 1) TG(2 N + 1)**, N = i + i₂ + 1, for the kernel of the slice
  HB is the conclusion of ym/BoxEx.box; the other hypotheses are conditions on numbers, the lower bound hB of the trace (ym/PsiNum) and the size hU of what is cut (ym/CutWt).
  Lean 4 core only, no axioms.
-/
import ym.HalfCut
import ym.FlatCel

namespace BoxAsm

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
open FlatCel (Cs)

/-- **two cut kernels** -/
theorem kc_le (nl m : Nat) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (D : Q) (F G : Cp nl m → Cp nl m → Q) (θ : Q) (h : ∀ x y, ratO.le (F x y) (ratR.mul θ (G x y))) (x y : Cp nl m) :
    ratO.le (kc nl m a b n s t L P D F x y) (ratR.mul θ (kc nl m a b n s t L P D G x y)) := by
  cases StepCut.kc_c nl m a b n s t L P D F x y with
  | inr e =>
    have g : kc nl m a b n s t L P D G x y = G x y := by
      unfold kc
      rw [e.1]
    rw [e.2, g]
    exact h x y
  | inl e =>
    cases c : StepCut.ct nl m a b n s t L P D x y with
    | true =>
      have f : kc nl m a b n s t L P D F x y = F x y := by
        unfold kc
        rw [c]
      have g : kc nl m a b n s t L P D G x y = G x y := by
        unfold kc
        rw [c]
      rw [f, g]
      exact h x y
    | false =>
      have g : kc nl m a b n s t L P D G x y = ratR.zero := by
        unfold kc
        rw [c]
      rw [e, g]
      exact R2aAbs.leq ratR ratO _ _ (by lib_ring)

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (s1 j1 r1 : Q) (s0 : ratO.le ratR.zero s1) (j10 : ratO.le ratR.zero j1) (jn : ratR.add j1 j1 ≠ ratR.zero)
  (hj1 : ratR.mul j1 s1 = ratR.one) (hs1 : ratO.le (ratR.mul (cN ratR (Pb (cu (q + 1)) m).length) r1) s1) (η : Q) (η0 : ratO.le ratR.zero η)
  (hη : ratO.le (ratR.mul (cN ratR (Nf q * Nf q)) s1) (ratR.mul η η))
variable (a b n : Q) (s t : Nat → Nat) (L : List Nat) (D Ma : Q) (Kt : Nat) (Z : Lat (m + m + 3 + m) m a b n s t L) (an : a ≠ ratR.zero) (bn : b ≠ ratR.zero) (nn : n ≠ ratR.zero)
  (r σ p1 : Q) (r0 : ratO.le ratR.zero r) (σ0 : ratO.le ratR.zero σ) (p0 : ratO.le ratR.zero p1) (hr : ratO.le D (ratR.mul a (ratR.mul r r))) (hσ : ratO.le (ratR.add D D) (ratR.mul n (ratR.mul σ σ)))
  (hp : ratO.le D (ratR.mul b (ratR.mul p1 p1)))
  (hr1 : ratO.le (ratR.mul (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1)) r1)
  (Ng : Nat) (N0 : ratR.mul (cN ratR Ng) (cN ratR Ng) ≠ ratR.zero) (δ1 : Q) (δ10 : ratO.le ratR.zero δ1) (hδ1 : ratO.le (cN ratR 4) (ratR.mul (ratR.mul (cN ratR Ng) (cN ratR Ng)) (ratR.mul δ1 δ1)))

/-- the radius of the cells -/
def Rd : Q := ratR.add (ratR.add σ (ratR.add (ratR.add η (ratR.add δ1 η)) σ)) σ

variable (β' ρ0 : Q) (β0 : ratO.le ratR.zero β') (ρ00 : ratO.le ratR.zero ρ0) (i M : Nat) (hN : i < M) (hc : ratO.le (Hh m r σ) β') (hM : ratO.le (ratR.add (Rd η σ δ1) (ratR.mul (cN ratR M) (Rh m r σ))) β')
  (w : Cp (m + m + 3 + m) m → Q) (ls : List (Cp (m + m + 3 + m) m)) (V : Cp (m + m + 3 + m) m → Cp (m + m + 3 + m) m → Q) (hV2 : ∀ h h' x z, V (h, x) z = V (h', x) z) (V0 : ∀ x y, ratO.le ratR.zero (V x y))
  (w0 : ∀ z, ratO.le ratR.zero (w z)) (θ : Q) (θ0 : ratO.le ratR.zero θ)
  (hθ : ∀ x y, ratO.le (V x y) (ratR.mul θ (ex Kt (ratR.add Ma (ratR.neg (E0 (m + m + 3 + m) m a b n s t L (Pb (cu (q + 1)) m) (tl m (fun i => i)) x y))))))
  (M0 : Q) (hB0 : ∀ x y, Bd M0 (ratR.add Ma (ratR.neg (E0 (m + m + 3 + m) m a b n s t L (Pb (cu (q + 1)) m) (tl m (fun i => i)) x y))))
  (HB : ∀ B : Cf ratR (m + m + 3 + m), (∀ i, i ∈ tl m (fun i => i) → vl ratR (m + m + 3 + m) B i = qo ratR) →
    Fl ratR ratO (vl ratR (m + m + 3 + m) B) (Pb (cu (q + 1)) m) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) →
    OwBox.Hb (m + m + 3 + m) m a b n s t L (Pb (cu (q + 1)) m) D Ma Kt w ls V i β' (Rd η σ δ1) ρ0 B)

include hV s0 j10 jn hj1 hs1 η0 hη Z an bn nn r0 σ0 p0 hr hσ hp hr1 N0 δ10 hδ1 β0 ρ00 hN hc hM hV2 V0 w0 θ0 hθ hB0 HB in
/-- **the exchange in the cells of the box** -/
theorem ow (l : List (Cp (m + m + 3 + m) m)) : OneWay.Ow ratR ratO (Cs q m b n D Ng l) (pow ratR w (kc (m + m + 3 + m) m a b n s t L (Pb (cu (q + 1)) m) D V) ls i) (pow ratR w V ls i)
    (ratR.mul (ratR.mul (pe ratR θ (i + 1)) (pe ratR θ (i + 1))) ρ0) := by
  refine OwBox.ow (m + m + 3 + m) m a b n s t L (Pb (cu (q + 1)) m) D Ma Kt Z an nn r σ r0 σ0 hr hσ β' (Rd η σ δ1) ρ0 β0 i M hN hc hM w ls V hV2 w0 _ θ θ0 ρ00 (fun x y => ?_)
    (BoxEx.fk_nn (m + m + 3 + m) m a b n s t L (Pb (cu (q + 1)) m) D Ma Kt M0 hB0) V0 (kc_le (m + m + 3 + m) m a b n s t L (Pb (cu (q + 1)) m) D V _ θ hθ) _ (fun c hc' => ?_)
  · cases StepCut.kc_c (m + m + 3 + m) m a b n s t L (Pb (cu (q + 1)) m) D V x y with
    | inl e =>
      rw [e]
      exact ratO.le_refl _
    | inr e =>
      rw [e.2]
      exact V0 x y
  · cases FlatCel.cover q m hV s1 j1 r1 s0 j10 jn hj1 hs1 η η0 hη a b n s t L D Z.a0 Z.b0 Z.n0 bn nn σ p1 σ0 p0 hσ hp hr1 Ng N0 δ1 δ10 hδ1 V l c hc' with
    | inl e => exact Or.inl e
    | inr e =>
      obtain ⟨B, h1, h2, h3⟩ := e
      exact Or.inr ⟨B, HB B h1 h2, h3⟩
end

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (s1 j1 r1 : Q) (s0 : ratO.le ratR.zero s1) (j10 : ratO.le ratR.zero j1) (jn : ratR.add j1 j1 ≠ ratR.zero)
  (hj1 : ratR.mul j1 s1 = ratR.one) (hs1 : ratO.le (ratR.mul (cN ratR (Pb (cu (q + 1)) m).length) r1) s1) (η : Q) (η0 : ratO.le ratR.zero η)
  (hη : ratO.le (ratR.mul (cN ratR (Nf q * Nf q)) s1) (ratR.mul η η))
variable (a b : Q) (s t : Nat → Nat) (L : List Nat) (k0 : Nat) (D Ma : Q) (Kt : Nat) (Z : Lat (m + m + 3 + m) m a b (cN ratR k0) s t L) (an : a ≠ ratR.zero) (bn : b ≠ ratR.zero) (nn : cN ratR k0 ≠ ratR.zero)
  (r σ p1 : Q) (r0 : ratO.le ratR.zero r) (σ0 : ratO.le ratR.zero σ) (p0 : ratO.le ratR.zero p1) (hr : ratO.le D (ratR.mul a (ratR.mul r r))) (hσ : ratO.le (ratR.add D D) (ratR.mul (cN ratR k0) (ratR.mul σ σ)))
  (hp : ratO.le D (ratR.mul b (ratR.mul p1 p1)))
  (hr1 : ratO.le (ratR.mul (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1)) r1)
  (Ng : Nat) (N0 : ratR.mul (cN ratR Ng) (cN ratR Ng) ≠ ratR.zero) (δ1 : Q) (δ10 : ratO.le ratR.zero δ1) (hδ1 : ratO.le (cN ratR 4) (ratR.mul (ratR.mul (cN ratR Ng) (cN ratR Ng)) (ratR.mul δ1 δ1)))
  (β' ρ0 : Q) (β0 : ratO.le ratR.zero β') (ρ00 : ratO.le ratR.zero ρ0) (i M : Nat) (hN : i < M) (hc : ratO.le (Hh m r σ) β') (hM : ratO.le (ratR.add (Rd η σ δ1) (ratR.mul (cN ratR M) (Rh m r σ))) β')
variable (d e : Q) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one) (d0 : ratO.le ratR.zero d) (e0 : ratO.le ratR.zero e)
  (Ex : Q) (hE : ∀ x y : Cf ratR (m + m + 3 + m), ratO.le (Ve (m + m + 3 + m) (ratR.add a a) (ratR.add b b) L (Pb (cu (q + 1)) m) Kt x y) Ex) (Ex0 : ratO.le ratR.zero Ex)
  (hL : ∀ l, l ∈ L → l < m + m + 3 + m) (hP : ∀ p, p ∈ Pb (cu (q + 1)) m → GaugeAct.Cl (m + m + 3 + m) s t p)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (e1 : Dx m a b L (Pb (cu (q + 1)) m) k0 Kt ≤ E) (e2 : (m + m + 3 + m) * (D0 a b L (Pb (cu (q + 1)) m) Kt * 2) ≤ E)
  (H : ∀ i, i < m → Lf (s i) (t i) i) (hd : ratR.mul (MomSize.pw ratR (I ratR w1 l1 (ps2 k0)) m) d = ratR.one) (m1 : 1 ≤ m)
  (hs : ∀ l, l < m + m + 3 + m → s l < m + 1) (ht : ∀ l, l < m + m + 3 + m → t l < m + 1)
  (wp : ∀ z, ratO.le ratR.zero (prw ratR (wn w1 (m + m + 3 + m)) (wn w1 m) z)) (wp1 : sm ratR (prw ratR (wn w1 (m + m + 3 + m)) (wn w1 m)) (prl (ln l1 (m + m + 3 + m)) (ln l1 m)) = ratR.one)
  (θ : Q) (θ0 : ratO.le ratR.zero θ)
  (hθ : ∀ x y, ratO.le (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e Kt x y)
    (ratR.mul θ (ex Kt (ratR.add Ma (ratR.neg (E0 (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) (tl m (fun i => i)) x y))))))
  (M0 : Q) (hB0 : ∀ x y, Bd M0 (ratR.add Ma (ratR.neg (E0 (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) (tl m (fun i => i)) x y))))
  (HB : ∀ B : Cf ratR (m + m + 3 + m), (∀ i, i ∈ tl m (fun i => i) → vl ratR (m + m + 3 + m) B i = qo ratR) →
    Fl ratR ratO (vl ratR (m + m + 3 + m) B) (Pb (cu (q + 1)) m) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) →
    OwBox.Hb (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) D Ma Kt (prw ratR (wn w1 (m + m + 3 + m)) (wn w1 m)) (prl (ln l1 (m + m + 3 + m)) (ln l1 m))
      (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e Kt) i β' (Rd η σ δ1) ρ0 B)
  (δ : Q) (δ0 : ratO.le ratR.zero δ)
  (hU : ∀ x y, ratO.le (ratR.add (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e Kt x y)
    (ratR.neg (kc (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) D (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e Kt) x y))) (ratR.mul δ (ratR.mul (ratR.mul e d) Ex)))
  (i2 : Nat) (B : Q) (hB : ratO.le (kk ratR Ex (i + i2 + 1)) (ratR.mul (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) Kt w1 l1) (i + i2 + 1)) B))
  (hδ : ratO.le (ratR.mul (ratR.mul (ratR.add (cN ratR (i + 1)) (cN ratR (i + 1))) δ) (ratR.mul (pe ratR d (i + i2 + 1 + 1)) B)) ratR.one)
  (j : Q) (j0 : ratO.le ratR.zero j) (hj : ratR.mul e j = ratR.one)

include hV s0 j10 jn hj1 hs1 η0 hη Z an bn nn r0 σ0 p0 hr hσ hp hr1 N0 δ10 hδ1 β0 ρ00 hN hc hM w0 w11 d0 e0 hE Ex0 hL hP hq e1 e2 H hd m1 hs ht wp wp1 θ0 hθ hB0 HB δ0 hU hB hδ j0 hj in
/-- **the loss of the slice of the box** -/
theorem loss : ratO.le (ratR.mul (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) Kt w1 l1) (i + i2 + 1)) (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) Kt w1 l1) (i + i2 + 1)))
    (ratR.mul (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (pe ratR θ (i + 1)) (pe ratR θ (i + 1))) ρ0))
      (cN ratR (GridKey.sz (GridKey.sz (Ng + Ng + 1) 4) 3 + 1))) (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) Kt w1 l1) (i + i2 + 1 + (i + i2 + 1) + 1))) := by
  have Vn := HalfCut.vp_nn (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e Kt Z.a0 Z.b0 d0 e0
  have O := ow q m hV s1 j1 r1 s0 j10 jn hj1 hs1 η η0 hη a b (cN ratR k0) s t L D Ma Kt Z an bn nn r σ p1 r0 σ0 p0 hr hσ hp hr1 Ng N0 δ1 δ10 hδ1 β' ρ0 β0 ρ00 i M hN hc hM
    (prw ratR (wn w1 (m + m + 3 + m)) (wn w1 m)) (prl (ln l1 (m + m + 3 + m)) (ln l1 m)) (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e Kt) (fun _ _ _ _ => rfl) Vn wp θ θ0 hθ M0 hB0 HB
    (prl (ln l1 (m + m + 3 + m)) (ln l1 m))
  have g := HalfCut.loss (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e Kt w1 l1 Z.a0 Z.b0 w0 w11 d0 e0 Ex hE hL hP E hq e1 e2 Z.hm H hd m1 hs ht wp wp1
    (kc (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) D (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e Kt)) δ δ0 hU i i2 B hB hδ Ex0 j j0 hj
    (fun x y => by
      cases StepCut.kc_c (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) D (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e Kt) x y with
      | inl e =>
        rw [e]
        exact ratO.le_refl _
      | inr e =>
        rw [e.2]
        exact Vn x y)
    (fun x y => by
      cases StepCut.kc_c (m + m + 3 + m) m a b (cN ratR k0) s t L (Pb (cu (q + 1)) m) D (Vp (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) k0 d e Kt) x y with
      | inl e =>
        rw [e]
        exact Vn x y
      | inr e =>
        rw [e.2]
        exact ratO.le_refl _)
    (Cs q m b (cN ratR k0) D Ng (prl (ln l1 (m + m + 3 + m)) (ln l1 m))) (FlatCel.sums q m b (cN ratR k0) D Ng _) _
    (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (TreeKer.pe_nn θ θ0 _) (TreeKer.pe_nn θ θ0 _)) ρ00) O
  exact ratO.le_trans _ _ _ g (R2aAbs.leq ratR ratO _ _ (congrArg (fun z : Nat => ratR.mul (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (pe ratR θ (i + 1)) (pe ratR θ (i + 1))) ρ0)) (cN ratR z))
    (TG w1 l1 (m + m + 3 + m) (Ws (m + m + 3 + m) m a b s t L (Pb (cu (q + 1)) m) Kt w1 l1) (i + i2 + 1 + (i + i2 + 1) + 1))) (FlatCel.num q m b (cN ratR k0) D Ng (prl (ln l1 (m + m + 3 + m)) (ln l1 m)))))
end

end BoxAsm
#print axioms BoxAsm.kc_le
#print axioms BoxAsm.ow
#print axioms BoxAsm.loss
