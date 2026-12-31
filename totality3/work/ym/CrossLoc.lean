/-
  ym/CrossLoc — T45, CL1-b3 (Band0, region of BandP, step 47m-10k): the loss of the box from the cross ratio of the kernel cut to the good points.
    split    the closed paths which leave the good points during the first or the last a + 1 steps are at most 2 (a + 2) times those which start at a bad point
    lossY    **the cross ratio ym/CrossGo.Cr for the powers of χ V χ on N cells, and 2 (a + 2) P(bad) ≤ 1/2, give (h t)² ≤ ρ⁸ N Σ Σ (V^(n+1))²**, h = 1/2
    box      **for the box: TN(n)² ≤ 4 ρ⁸ N TN(2 n + 1)**
  The kernel χ V χ only sees the good points, so a comparison of one step with a relative error ε at good points passes to its a + 1 steps with (1 + ε)^(a+1).
  OPEN for the box: the cross ratio of the cut kernel, and the probability of the bad points at one time, now to be small against 1 / (a + 2).
  Lean 4 core only, no axioms.
-/
import ym.CutPath

namespace CrossLoc

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI
open UVRec (to_sub of_sub of_cert nn_add)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv GaugeAct TrunStep SliceLoss HaarSum KerSum
open SU2Char (cN)
open ChiExp (Exa)
open BoxKer (Tr)
open LossOrd (TN U)
open FibOne (mk3)
open BoxCel (Md)
open BoxModes (li)
open CelMom (T1)
open CrossGo (Go Ba Cr go_nn Bd)
open CutPath (cu En)

section
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type} (w : A → R) (l : List A) (V : A → A → R) (χ : A → Bool)

/-- the paths which leave the good points in the first steps -/
def Dy (a m : Nat) (y : A) : R := mk3 K l (Md K w l V m) (En K w l V χ a y) (pow K w V l a y)

/-- their number -/
theorem dy_sum (sV : ∀ x y, V x y = V y x) (a m : Nat) : sm K (fun y => K.mul (w y) (Dy K w l V χ a m y)) l = K.mul (cN K (a + 2)) (T1 K w l V (Ba K χ) (a + (m + a + 1) + 1)) := by
  rw [← CutPath.count K w l V χ a (m + a + 1)]
  refine sm_cg K _ _ (fun y => congrArg (K.mul (w y)) ?_) l
  refine sm_cg K _ _ (fun z => ?_) l
  dsimp only
  rw [PowSym.sg K w l V a m z y]
  refine Eq.trans ?_ (sm_sc K (K.mul (w z) (En K w l V χ a y z)) (fun z' => K.mul (w z') (K.mul (pow K w V l m z z') (pow K w V l a z' y))) l |>.trans ?_)
  · refine sm_cg K _ _ (fun z' => ?_) l
    rw [PowSym.sy K w l V sV a z' y]
    show K.mul (K.mul (En K w l V χ a y z) (K.mul (K.mul (w z) (pow K w V l m z z')) (w z'))) (pow K w V l a y z') = _
    generalize En K w l V χ a y z = x1
    generalize w z = x2
    generalize w z' = x3
    generalize pow K w V l m z z' = x4
    generalize pow K w V l a y z' = x5
    lib_ring
  · show K.mul (K.mul (w z) (En K w l V χ a y z)) (I K w l (fun z' => K.mul (pow K w V l m z z') (pow K w V l a z' y))) = _
    generalize I K w l (fun z' => K.mul (pow K w V l m z z') (pow K w V l a z' y)) = x1
    generalize w z = x2
    generalize En K w l V χ a y z = x3
    lib_ring

/-- **the closed paths and the cut closed paths** -/
theorem split (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (sV : ∀ x y, V x y = V y x) (a m : Nat) (y : A) :
    O.le (mk3 K l (Md K w l V m) (pow K w V l a y) (pow K w V l a y))
      (K.add (mk3 K l (Md K w l V m) (pow K w (cu K V χ) l a y) (pow K w (cu K V χ) l a y)) (K.add (Dy K w l V χ a m y) (Dy K w l V χ a m y))) := by
  have Pn := PathShift.pow_nn K O w V l w0 V0
  have Pc := PathShift.pow_nn K O w _ l w0 (CutPath.cu_nn K O V χ h1 V0)
  have M0 : ∀ z z', O.le K.zero (Md K w l V m z z') := fun z z' => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 z) (Pn m z z')) (w0 z')
  have E0 := CutPath.en_nn K O w l V χ h1 w0 V0 a y
  have le := CutPath.le_E K O w l V χ h1 w0 V0 a y
  have lo := CutPath.cu_le K O w l V χ h1 w0 V0 a y
  have q := FibAve.two K O l (fun z z' => K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (pow K w V l a y z'))
    (fun z z' => K.mul (K.mul (pow K w (cu K V χ) l a y z) (Md K w l V m z z')) (pow K w (cu K V χ) l a y z'))
    (fun z z' => K.add (K.mul (K.mul (En K w l V χ a y z) (Md K w l V m z z')) (pow K w V l a y z')) (K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (En K w l V χ a y z'))) K.one
    (fun z z' => by
      have c1 := O.mul_nonneg _ _ (M0 z z') (O.mul_nonneg _ _ (to_sub K O _ _ (le z)) (Pn a y z'))
      have c2 := O.mul_nonneg _ _ (M0 z z') (O.mul_nonneg _ _ (Pc a y z) (to_sub K O _ _ (le z')))
      have c3 := O.mul_nonneg _ _ (M0 z z') (O.mul_nonneg _ _ (to_sub K O _ _ (lo z)) (E0 z'))
      refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ c1 c2) c3) ?_
      generalize pow K w V l a y z = x1
      generalize pow K w V l a y z' = x2
      generalize pow K w (cu K V χ) l a y z = x3
      generalize pow K w (cu K V χ) l a y z' = x4
      generalize En K w l V χ a y z = x5
      generalize En K w l V χ a y z' = x6
      generalize Md K w l V m z z' = x7
      lib_ring)
  refine O.le_trans _ _ _ q (R2aAbs.leq K O _ _ ?_)
  have s : sm K (fun z => sm K (fun z' => K.add (K.mul (K.mul (En K w l V χ a y z) (Md K w l V m z z')) (pow K w V l a y z')) (K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (En K w l V χ a y z'))) l) l =
      K.add (Dy K w l V χ a m y) (mk3 K l (Md K w l V m) (pow K w V l a y) (En K w l V χ a y)) := by
    refine (sm_cg K _ _ (fun z => sm_ad K (fun z' => K.mul (K.mul (En K w l V χ a y z) (Md K w l V m z z')) (pow K w V l a y z')) (fun z' => K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (En K w l V χ a y z')) l) l).trans ?_
    exact sm_ad K (fun z => sm K (fun z' => K.mul (K.mul (En K w l V χ a y z) (Md K w l V m z z')) (pow K w V l a y z')) l) (fun z => sm K (fun z' => K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (En K w l V χ a y z')) l) l
  rw [s, FibPro.mk_sy K l (Md K w l V m) (CelMom.md_sy K w l V m sV) (pow K w V l a y) (En K w l V χ a y), K.one_mul]
  rfl

/-- **the loss from the cross ratio of the cut kernel** -/
theorem lossY (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (sV : ∀ x y, V x y = V y x) (a m : Nat)
    (C : List (List A)) (hC : li (fun c => c) C = l) (o zz : List A → A) (κ : List A → R) (r ρ h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (κ0 : ∀ c, O.le K.zero (κ c)) (hκ : ∀ c, K.mul (κ c) (pow K w (cu K V χ) l a (o c) (zz c)) = K.one) (r0 : O.le K.zero r) (hr : K.mul r ρ = K.one)
    (H : Cr K O (pow K w (cu K V χ) l a) χ C o zz ρ)
    (hb : O.le (K.add (K.mul (cN K (a + 2)) (T1 K w l V (Ba K χ) (a + (m + a + 1) + 1))) (K.mul (cN K (a + 2)) (T1 K w l V (Ba K χ) (a + (m + a + 1) + 1))))
      (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p)))) :
    O.le (K.mul (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p))) (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p))))
      (K.mul (K.mul (K.mul (K.mul (K.mul ρ ρ) (K.mul ρ ρ)) (K.mul (K.mul ρ ρ) (K.mul ρ ρ))) (cN K C.length))
        (I K w l (fun p => I K w l (fun q => K.mul (pow K w V l (a + (m + a + 1) + 1) p q) (pow K w V l (a + (m + a + 1) + 1) p q))))) := by
  have Pn := PathShift.pow_nn K O w V l w0 V0
  have Pc := PathShift.pow_nn K O w _ l w0 (CutPath.cu_nn K O V χ h1 V0)
  have M0 : ∀ z z', O.le K.zero (Md K w l V m z z') := fun z z' => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 z) (Pn m z z')) (w0 z')
  have g0 := go_nn K O χ h1
  have lo := CutPath.cu_le K O w l V χ h1 w0 V0 a
  have lw : ∀ c, c ∈ C → ∀ y, y ∈ c → ∀ z, O.le (K.mul (CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c) y) (CrossGo.W K (pow K w (cu K V χ) l a) χ (o c) (K.mul (κ c) r) z)) (pow K w V l a y z) := fun c hc y hy z =>
    O.le_trans _ _ _ (CrossGo.low K O (pow K w (cu K V χ) l a) (Pc a) χ (o c) (zz c) y z (κ c) r ρ (κ0 c) r0 (hκ c) hr (fun gy gz => (H c hc y hy gy z gz).1)) (lo y z)
  have uw : ∀ c, c ∈ C → ∀ y, y ∈ c → ∀ z, O.le (pow K w (cu K V χ) l a y z)
      (K.mul (K.mul (K.mul ρ ρ) (CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c) y)) (CrossGo.W K (pow K w (cu K V χ) l a) χ (o c) (K.mul (κ c) r) z)) := fun c hc y hy z => by
    have t := CrossGo.up K O (pow K w (cu K V χ) l a) χ (o c) (zz c) y z (κ c) r ρ (κ0 c) (hκ c) hr (fun gy gz => (H c hc y hy gy z gz).2)
    have e : K.mul (K.mul (Go K χ y) (Go K χ z)) (pow K w (cu K V χ) l a y z) = pow K w (cu K V χ) l a y z := by
      refine Eq.trans (b := K.mul (K.mul (Go K χ y) (pow K w (cu K V χ) l a y z)) (Go K χ z)) ?_ (by rw [CutPath.ab1, CutPath.ab2])
      generalize Go K χ y = x1
      generalize Go K χ z = x2
      generalize pow K w (cu K V χ) l a y z = x3
      lib_ring
    rw [e] at t
    exact t
  have u0 : ∀ (c : List A) y, O.le K.zero (CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c) y) := fun c y => O.mul_nonneg _ _ (g0 y) (Pc a _ _)
  have W0 : ∀ (c : List A) z, O.le K.zero (CrossGo.W K (pow K w (cu K V χ) l a) χ (o c) (K.mul (κ c) r) z) := fun c z => O.mul_nonneg _ _ (g0 z) (O.mul_nonneg _ _ (Pc a _ _) (O.mul_nonneg _ _ (κ0 c) r0))
  have eh : K.add K.one (K.neg h) = h := by
    rw [← hh]
    lib_ring
  have T0 : O.le K.zero (tr K w (pow K w V l (a + (m + a + 1) + 1)) l) := sm_nn K O _ _ (fun p _ => O.mul_nonneg _ _ (w0 p) (Pn _ p p))
  have eB := dy_sum K w l V χ sV a m
  have et := BoxCel.thr K w l V sV a m
  rw [← BoxCel.hs_I]
  change O.le (K.mul (K.mul h (tr K w (pow K w V l (a + (m + a + 1) + 1)) l)) (K.mul h (tr K w (pow K w V l (a + (m + a + 1) + 1)) l))) _
  change O.le _ (K.mul h (tr K w (pow K w V l (a + (m + a + 1) + 1)) l)) at hb
  generalize a + (m + a + 1) + 1 = n at hb T0 eB et ⊢
  have z := FibCel.cells K O h1 w w0 (pow K w V l n) C (fun c => CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c))
    (fun c => mk3 K l (Md K w l V m) (CrossGo.W K (pow K w (cu K V χ) l a) χ (o c) (K.mul (κ c) r)) (CrossGo.W K (pow K w (cu K V χ) l a) χ (o c) (K.mul (κ c) r)))
    (fun _ y => K.add (Dy K w l V χ a m y) (Dy K w l V χ a m y)) (K.mul (K.mul ρ ρ) (K.mul ρ ρ)) h
    (TwistGap.sq0 K O _) (fun c => FibPro.mk_nn K O l _ M0 _ _ (W0 c) (W0 c)) u0
    (fun c hc y hy y' hy' => by
      show O.le (K.mul (K.mul (CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c) y) (CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c) y')) _) (pow K w V l n y y')
      rw [et y y', ← FibOne.val K l (Md K w l V m) _ (CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c) y) (CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c) y')]
      exact FibOne.mono K O l _ M0 _ _ _ _ (fun z => O.mul_nonneg _ _ (u0 c y) (W0 c z)) (fun z => O.mul_nonneg _ _ (u0 c y') (W0 c z)) (lw c hc y hy) (lw c hc y' hy'))
    (fun c hc y hy => by
      have p := FibOne.mono K O l _ M0 _ _ _ _ (Pc a y) (Pc a y) (uw c hc y hy) (uw c hc y hy)
      rw [FibOne.val K l (Md K w l V m) _ (K.mul (K.mul ρ ρ) (CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c) y)) (K.mul (K.mul ρ ρ) (CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c) y))] at p
      rw [et y y]
      refine O.le_trans _ _ _ (split K O w l V χ h1 w0 V0 sV a m y) (of_cert K O _ _ _ (to_sub K O _ _ p) ?_)
      unfold FibCel.pk
      generalize mk3 K l (Md K w l V m) (CrossGo.W K (pow K w (cu K V χ) l a) χ (o c) (K.mul (κ c) r)) (CrossGo.W K (pow K w (cu K V χ) l a) χ (o c) (K.mul (κ c) r)) = x1
      generalize mk3 K l (Md K w l V m) (pow K w (cu K V χ) l a y) (pow K w (cu K V χ) l a y) = x2
      generalize Dy K w l V χ a m y = x3
      generalize CrossGo.u K (pow K w (cu K V χ) l a) χ (zz c) y = x4
      lib_ring)
    (by
      rw [← CelMom.sm_li K (fun y => K.mul (w y) (K.add (Dy K w l V χ a m y) (Dy K w l V χ a m y))) C, hC]
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) hb
      rw [← eB, ← sm_ad]
      refine sm_cg K _ _ (fun y => ?_) l
      generalize Dy K w l V χ a m y = x1
      generalize w y = x2
      lib_ring)
    (by
      rw [eh, hC]
      exact O.mul_nonneg _ _ h0 T0)
  rw [eh, hC] at z
  exact z
end

/-! ## the box -/

section
variable (L : Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (g : Q) (hg : ratO.le ratR.zero g)

/-- the bad points at one time, with the number of the steps -/
def Bp (L : Tr) (m : Nat) (g : Q) (N a n : Nat) (w : Un ratR → Q) (l : List (Un ratR)) (χ : SliceGp.Cf ratR (m + m + 3 + m) → Bool) : Q :=
  ratR.mul (cN ratR (a + 2)) (T1 ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) (Ba ratR χ) n)

include hV hg in
/-- **the loss of the box from the cross ratio of the cut kernel** -/
theorem box (a q : Nat) : ∃ N1, ∀ j, ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → (∀ u, ratO.le ratR.zero (w u)) → Exa w l D →
    ∀ (C : List (List (SliceGp.Cf ratR (m + m + 3 + m)))), li (fun c => c) C = ln l (m + m + 3 + m) →
    ∀ (χ : SliceGp.Cf ratR (m + m + 3 + m) → Bool) (o zz : List (SliceGp.Cf ratR (m + m + 3 + m)) → SliceGp.Cf ratR (m + m + 3 + m)) (ρ : Q), YMChain.Pos ratR ratO ρ →
    (∀ c, YMChain.Pos ratR ratO (pow ratR (wn w (m + m + 3 + m)) (cu ratR (U L m g (N1 + j)) χ) (ln l (m + m + 3 + m)) a (o c) (zz c))) →
    Cr ratR ratO (pow ratR (wn w (m + m + 3 + m)) (cu ratR (U L m g (N1 + j)) χ) (ln l (m + m + 3 + m)) a) χ C o zz ρ →
    ratO.le (ratR.add (ratR.add (Bp L m g (N1 + j) a (a + (q + a + 1) + 1) w l χ) (Bp L m g (N1 + j) a (a + (q + a + 1) + 1) w l χ))
      (ratR.add (Bp L m g (N1 + j) a (a + (q + a + 1) + 1) w l χ) (Bp L m g (N1 + j) a (a + (q + a + 1) + 1) w l χ))) (TN L g (N1 + j) (a + (q + a + 1) + 1)) →
    ratO.le (ratR.mul (TN L g (N1 + j) (a + (q + a + 1) + 1)) (TN L g (N1 + j) (a + (q + a + 1) + 1)))
      (ratR.add (ratR.add (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))) (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))))
        (ratR.add (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))) (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))))) := by
  obtain ⟨N1, hu⟩ := BoxCel.u_nn L m hV g hg
  refine ⟨N1, fun j => ?_⟩
  obtain ⟨Du, u0⟩ := hu j
  generalize N1 + j = N at u0 ⊢
  have X := fun (w : Un ratR → Q) (l : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w u)) (hU : ∀ x y, ratO.le ratR.zero (U L m g N x y)) (χ : SliceGp.Cf ratR (m + m + 3 + m) → Bool) =>
    lossY ratR ratO (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) χ (GaussPos.one_nn ratR ratO) (wn_nn w w0 (m + m + 3 + m)) hU (LossOrd.u_sy L m hV g N) a q
  generalize a + (q + a + 1) + 1 = n at X ⊢
  obtain ⟨D1, n1⟩ := LossOrd.norm L m hV g N n
  obtain ⟨D2, n2⟩ := LossOrd.norm L m hV g N (n + n + 1)
  refine ⟨Du + (D1 + D2), fun D w l hD w0 hx C hC χ o zz ρ hρ hP H hb => ?_⟩
  have i1 : Du ≤ D := Nat.le_trans (Nat.le_add_right _ _) hD
  have i2 : D1 ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_add_right D1 D2) (Nat.le_add_left _ _)) hD
  have i3 : D2 ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_add_left D2 D1) (Nat.le_add_left _ _)) hD
  have inv : ∀ x, YMChain.Pos ratR ratO x → ratR.mul (invQ x) x = ratR.one := fun x hx => (ratR.mul_comm _ _).trans (mul_invQ x hx.2)
  rw [n1 D w l i2 hx] at hb
  have r := X w l w0 (u0 D w l i1 w0 hx) χ C hC o zz
    (fun c => invQ (pow ratR (wn w (m + m + 3 + m)) (cu ratR (U L m g N) χ) (ln l (m + m + 3 + m)) a (o c) (zz c))) (invQ ρ) ρ RpTwist.hf RpTwist.hf2 RpTwist.hf_nn
    (fun c => (SphPos.inv_pos _ (hP c)).1) (fun c => inv _ (hP c)) (SphPos.inv_pos _ hρ).1 (inv _ hρ) H (by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ RpTwist.hf_nn (to_sub ratR ratO _ _ hb)) ?_
      unfold Bp
      generalize ratR.mul (cN ratR (a + 2)) (T1 ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) (Ba ratR χ) n) = x1
      generalize I ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (fun p => pow ratR (wn w (m + m + 3 + m)) (U L m g N) (ln l (m + m + 3 + m)) n p p) = x2
      refine Eq.trans (b := ratR.add (ratR.mul RpTwist.hf x2) (ratR.neg (ratR.mul (ratR.add RpTwist.hf RpTwist.hf) (ratR.add x1 x1)))) ?_ ?_
      · rw [RpTwist.hf2]
        generalize RpTwist.hf = s
        lib_ring
      · generalize RpTwist.hf = s
        lib_ring)
  rw [LossOrd.hs_tr (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) n (LossOrd.u_sy L m hV g N), ← n1 D w l i2 hx, ← n2 D w l i3 hx] at r
  exact CelMom.half_le RpTwist.hf _ _ RpTwist.hf2 r
end

end CrossLoc
#print axioms CrossLoc.dy_sum
#print axioms CrossLoc.split
#print axioms CrossLoc.lossY
#print axioms CrossLoc.box
