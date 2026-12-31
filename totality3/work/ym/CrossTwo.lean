/-
  ym/CrossTwo — T45, CL1-b3 (Band0, region of BandP, step 47m-10l): the loss of the box from two inequalities with a kernel in the middle.
  A = V^(a+1), A' the power of the kernel cut to the good points, B any kernel ≥ 0, and for each of N cells a point o, a point z0 and a number d > 0.
    Cr2      for good y in the cell and good z:  B(y,z0) B(o,z) ≤ ρ A(y,z) d  and  A'(y,z) d ≤ ρ B(y,z0) B(o,z)
    lossZ    **Cr2 and 2 (a + 2) P(bad) ≤ 1/2 give (h t)² ≤ ρ⁸ N Σ Σ (V^(n+1))²**, h = 1/2
    box      **for the box: TN(n)² ≤ 4 ρ⁸ N TN(2 n + 1)**
  Why the middle kernel: the ends of two paths y → z, o → z0 are exchanged by shifting them by h(t) (z0 - z) in opposite directions, and shifted paths leave
  the good points a little.  With B cut to a larger set both inequalities are of the same kind, paths in one set are shifted into a larger one, and for the
  first of them nothing is asked of the shifted path.  d compares A'(o,z0) with A(o,z0) at one pair of points only.
  OPEN for the box: Cr2 and the probability of the bad points.
  Lean 4 core only, no axioms.
-/
import ym.CrossLoc

namespace CrossTwo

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
open CrossGo (Go Ba go_nn Bd)
open CutPath (cu En)
open CrossLoc (Dy dy_sum)

section
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type}

/-- **the two inequalities (open for the box)** -/
def Cr2 (A1 A2 B : A → A → R) (χ : A → Bool) (C : List (List A)) (o zz : List A → A) (d : List A → R) (ρ : R) : Prop :=
  ∀ c, c ∈ C → ∀ y, y ∈ c → χ y = true → ∀ z, χ z = true →
    O.le (K.mul (B y (zz c)) (B (o c) z)) (K.mul ρ (K.mul (A2 y z) (d c))) ∧ O.le (K.mul (A1 y z) (d c)) (K.mul ρ (K.mul (B y (zz c)) (B (o c) z)))

variable (χ : A → Bool)

theorem low (y z : A) (b1 b2 x d κ r ρ : R) (x0 : O.le K.zero x) (κ0 : O.le K.zero κ) (r0 : O.le K.zero r) (hκ : K.mul κ d = K.one) (hr : K.mul r ρ = K.one)
    (h : χ y = true → χ z = true → O.le (K.mul b1 b2) (K.mul ρ (K.mul x d))) :
    O.le (K.mul (K.mul (Go K χ y) b1) (K.mul (Go K χ z) (K.mul b2 (K.mul κ r)))) x := by
  unfold Go
  cases hy : χ y with
  | false =>
    refine of_cert K O _ _ _ x0 ?_
    show K.add x (K.neg (K.mul (K.mul K.zero b1) (K.mul (cond (χ z) K.one K.zero) (K.mul b2 (K.mul κ r))))) = x
    generalize cond (χ z) K.one K.zero = s
    lib_ring
  | true =>
    cases hz : χ z with
    | false =>
      refine of_cert K O _ _ _ x0 ?_
      show K.add x (K.neg (K.mul (K.mul K.one b1) (K.mul K.zero (K.mul b2 (K.mul κ r))))) = x
      lib_ring
    | true =>
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ κ0 r0) (to_sub K O _ _ (h hy hz))) ?_
      show K.add x (K.neg (K.mul (K.mul K.one b1) (K.mul K.one (K.mul b2 (K.mul κ r))))) = _
      refine Eq.trans (b := K.add (K.mul (K.mul (K.mul κ d) (K.mul r ρ)) x) (K.neg (K.mul (K.mul K.one b1) (K.mul K.one (K.mul b2 (K.mul κ r)))))) ?_ (by lib_ring)
      rw [hκ, hr]
      lib_ring

theorem up (y z : A) (b1 b2 x d κ r ρ : R) (κ0 : O.le K.zero κ) (hκ : K.mul κ d = K.one) (hr : K.mul r ρ = K.one)
    (h : χ y = true → χ z = true → O.le (K.mul x d) (K.mul ρ (K.mul b1 b2))) :
    O.le (K.mul (K.mul (Go K χ y) (Go K χ z)) x) (K.mul (K.mul (K.mul ρ ρ) (K.mul (Go K χ y) b1)) (K.mul (Go K χ z) (K.mul b2 (K.mul κ r)))) := by
  unfold Go
  cases hy : χ y with
  | false =>
    refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
    show K.add (K.mul (K.mul (K.mul ρ ρ) (K.mul K.zero b1)) (K.mul (cond (χ z) K.one K.zero) (K.mul b2 (K.mul κ r)))) (K.neg (K.mul (K.mul K.zero (cond (χ z) K.one K.zero)) x)) = K.zero
    generalize cond (χ z) K.one K.zero = s
    lib_ring
  | true =>
    cases hz : χ z with
    | false =>
      refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
      show K.add (K.mul (K.mul (K.mul ρ ρ) (K.mul K.one b1)) (K.mul K.zero (K.mul b2 (K.mul κ r)))) (K.neg (K.mul (K.mul K.one K.zero) x)) = K.zero
      lib_ring
    | true =>
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ κ0 (to_sub K O _ _ (h hy hz))) ?_
      show K.add (K.mul (K.mul (K.mul ρ ρ) (K.mul K.one b1)) (K.mul K.one (K.mul b2 (K.mul κ r)))) (K.neg (K.mul (K.mul K.one K.one) x)) = _
      refine Eq.trans (b := K.add (K.mul (K.mul r ρ) (K.mul (K.mul ρ κ) (K.mul b1 b2))) (K.neg (K.mul (K.mul κ d) x))) ?_ ?_
      · rw [hκ]
        lib_ring
      · rw [hr]
        lib_ring

variable (w : A → R) (l : List A) (V : A → A → R)

/-- **the loss from two inequalities** -/
theorem lossZ (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (sV : ∀ x y, V x y = V y x) (a m : Nat)
    (C : List (List A)) (hC : li (fun c => c) C = l) (o zz : List A → A) (κ : List A → R) (r ρ h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (B : A → A → R) (B0 : ∀ x y, O.le K.zero (B x y)) (d : List A → R) (κ0 : ∀ c, O.le K.zero (κ c)) (hκ : ∀ c, K.mul (κ c) (d c) = K.one) (r0 : O.le K.zero r) (hr : K.mul r ρ = K.one)
    (H : Cr2 K O (pow K w (cu K V χ) l a) (pow K w V l a) B χ C o zz d ρ)
    (hb : O.le (K.add (K.mul (cN K (a + 2)) (T1 K w l V (Ba K χ) (a + (m + a + 1) + 1))) (K.mul (cN K (a + 2)) (T1 K w l V (Ba K χ) (a + (m + a + 1) + 1))))
      (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p)))) :
    O.le (K.mul (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p))) (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p))))
      (K.mul (K.mul (K.mul (K.mul (K.mul ρ ρ) (K.mul ρ ρ)) (K.mul (K.mul ρ ρ) (K.mul ρ ρ))) (cN K C.length))
        (I K w l (fun p => I K w l (fun q => K.mul (pow K w V l (a + (m + a + 1) + 1) p q) (pow K w V l (a + (m + a + 1) + 1) p q))))) := by
  have Pn := PathShift.pow_nn K O w V l w0 V0
  have Pc := PathShift.pow_nn K O w _ l w0 (CutPath.cu_nn K O V χ h1 V0)
  have M0 : ∀ z z', O.le K.zero (Md K w l V m z z') := fun z z' => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 z) (Pn m z z')) (w0 z')
  have g0 := go_nn K O χ h1
  have lw : ∀ c, c ∈ C → ∀ y, y ∈ c → ∀ z, O.le (K.mul (CrossGo.u K B χ (zz c) y) (CrossGo.W K B χ (o c) (K.mul (κ c) r) z)) (pow K w V l a y z) := fun c hc y hy z =>
    low K O χ y z (B y (zz c)) (B (o c) z) (pow K w V l a y z) (d c) (κ c) r ρ (Pn a y z) (κ0 c) r0 (hκ c) hr (fun gy gz => (H c hc y hy gy z gz).1)
  have uw : ∀ c, c ∈ C → ∀ y, y ∈ c → ∀ z, O.le (pow K w (cu K V χ) l a y z)
      (K.mul (K.mul (K.mul ρ ρ) (CrossGo.u K B χ (zz c) y)) (CrossGo.W K B χ (o c) (K.mul (κ c) r) z)) := fun c hc y hy z => by
    have t := up K O χ y z (B y (zz c)) (B (o c) z) (pow K w (cu K V χ) l a y z) (d c) (κ c) r ρ (κ0 c) (hκ c) hr (fun gy gz => (H c hc y hy gy z gz).2)
    have e : K.mul (K.mul (Go K χ y) (Go K χ z)) (pow K w (cu K V χ) l a y z) = pow K w (cu K V χ) l a y z := by
      refine Eq.trans (b := K.mul (K.mul (Go K χ y) (pow K w (cu K V χ) l a y z)) (Go K χ z)) ?_ (by rw [CutPath.ab1, CutPath.ab2])
      generalize Go K χ y = x1
      generalize Go K χ z = x2
      generalize pow K w (cu K V χ) l a y z = x3
      lib_ring
    rw [e] at t
    exact t
  have u0 : ∀ (c : List A) y, O.le K.zero (CrossGo.u K B χ (zz c) y) := fun c y => O.mul_nonneg _ _ (g0 y) (B0 _ _)
  have W0 : ∀ (c : List A) z, O.le K.zero (CrossGo.W K B χ (o c) (K.mul (κ c) r) z) := fun c z => O.mul_nonneg _ _ (g0 z) (O.mul_nonneg _ _ (B0 _ _) (O.mul_nonneg _ _ (κ0 c) r0))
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
  have z := FibCel.cells K O h1 w w0 (pow K w V l n) C (fun c => CrossGo.u K B χ (zz c))
    (fun c => mk3 K l (Md K w l V m) (CrossGo.W K B χ (o c) (K.mul (κ c) r)) (CrossGo.W K B χ (o c) (K.mul (κ c) r)))
    (fun _ y => K.add (Dy K w l V χ a m y) (Dy K w l V χ a m y)) (K.mul (K.mul ρ ρ) (K.mul ρ ρ)) h
    (TwistGap.sq0 K O _) (fun c => FibPro.mk_nn K O l _ M0 _ _ (W0 c) (W0 c)) u0
    (fun c hc y hy y' hy' => by
      show O.le (K.mul (K.mul (CrossGo.u K B χ (zz c) y) (CrossGo.u K B χ (zz c) y')) _) (pow K w V l n y y')
      rw [et y y', ← FibOne.val K l (Md K w l V m) _ (CrossGo.u K B χ (zz c) y) (CrossGo.u K B χ (zz c) y')]
      exact FibOne.mono K O l _ M0 _ _ _ _ (fun z => O.mul_nonneg _ _ (u0 c y) (W0 c z)) (fun z => O.mul_nonneg _ _ (u0 c y') (W0 c z)) (lw c hc y hy) (lw c hc y' hy'))
    (fun c hc y hy => by
      have p := FibOne.mono K O l _ M0 _ _ _ _ (Pc a y) (Pc a y) (uw c hc y hy) (uw c hc y hy)
      rw [FibOne.val K l (Md K w l V m) _ (K.mul (K.mul ρ ρ) (CrossGo.u K B χ (zz c) y)) (K.mul (K.mul ρ ρ) (CrossGo.u K B χ (zz c) y))] at p
      rw [et y y]
      refine O.le_trans _ _ _ (CrossLoc.split K O w l V χ h1 w0 V0 sV a m y) (of_cert K O _ _ _ (to_sub K O _ _ p) ?_)
      unfold FibCel.pk
      generalize mk3 K l (Md K w l V m) (CrossGo.W K B χ (o c) (K.mul (κ c) r)) (CrossGo.W K B χ (o c) (K.mul (κ c) r)) = x1
      generalize mk3 K l (Md K w l V m) (pow K w (cu K V χ) l a y) (pow K w (cu K V χ) l a y) = x2
      generalize Dy K w l V χ a m y = x3
      generalize CrossGo.u K B χ (zz c) y = x4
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


include hV hg in
/-- **the loss of the box from two inequalities** -/
theorem box (a q : Nat) : ∃ N1, ∀ j, ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → (∀ u, ratO.le ratR.zero (w u)) → Exa w l D →
    ∀ (C : List (List (SliceGp.Cf ratR (m + m + 3 + m)))), li (fun c => c) C = ln l (m + m + 3 + m) →
    ∀ (χ : SliceGp.Cf ratR (m + m + 3 + m) → Bool) (o zz : List (SliceGp.Cf ratR (m + m + 3 + m)) → SliceGp.Cf ratR (m + m + 3 + m)) (ρ : Q), YMChain.Pos ratR ratO ρ →
    ∀ (B : SliceGp.Cf ratR (m + m + 3 + m) → SliceGp.Cf ratR (m + m + 3 + m) → Q) (d : List (SliceGp.Cf ratR (m + m + 3 + m)) → Q), (∀ x y, ratO.le ratR.zero (B x y)) → (∀ c, YMChain.Pos ratR ratO (d c)) →
    Cr2 ratR ratO (pow ratR (wn w (m + m + 3 + m)) (cu ratR (U L m g (N1 + j)) χ) (ln l (m + m + 3 + m)) a) (pow ratR (wn w (m + m + 3 + m)) (U L m g (N1 + j)) (ln l (m + m + 3 + m)) a) B χ C o zz d ρ →
    ratO.le (ratR.add (ratR.add (CrossLoc.Bp L m g (N1 + j) a (a + (q + a + 1) + 1) w l χ) (CrossLoc.Bp L m g (N1 + j) a (a + (q + a + 1) + 1) w l χ))
      (ratR.add (CrossLoc.Bp L m g (N1 + j) a (a + (q + a + 1) + 1) w l χ) (CrossLoc.Bp L m g (N1 + j) a (a + (q + a + 1) + 1) w l χ))) (TN L g (N1 + j) (a + (q + a + 1) + 1)) →
    ratO.le (ratR.mul (TN L g (N1 + j) (a + (q + a + 1) + 1)) (TN L g (N1 + j) (a + (q + a + 1) + 1)))
      (ratR.add (ratR.add (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))) (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))))
        (ratR.add (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))) (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))))) := by
  obtain ⟨N1, hu⟩ := BoxCel.u_nn L m hV g hg
  refine ⟨N1, fun j => ?_⟩
  obtain ⟨Du, u0⟩ := hu j
  generalize N1 + j = N at u0 ⊢
  have X := fun (w : Un ratR → Q) (l : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w u)) (hU : ∀ x y, ratO.le ratR.zero (U L m g N x y)) (χ : SliceGp.Cf ratR (m + m + 3 + m) → Bool) =>
    lossZ ratR ratO χ (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) (GaussPos.one_nn ratR ratO) (wn_nn w w0 (m + m + 3 + m)) hU (LossOrd.u_sy L m hV g N) a q
  generalize a + (q + a + 1) + 1 = n at X ⊢
  obtain ⟨D1, n1⟩ := LossOrd.norm L m hV g N n
  obtain ⟨D2, n2⟩ := LossOrd.norm L m hV g N (n + n + 1)
  refine ⟨Du + (D1 + D2), fun D w l hD w0 hx C hC χ o zz ρ hρ B d B0 hP H hb => ?_⟩
  have i1 : Du ≤ D := Nat.le_trans (Nat.le_add_right _ _) hD
  have i2 : D1 ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_add_right D1 D2) (Nat.le_add_left _ _)) hD
  have i3 : D2 ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_add_left D2 D1) (Nat.le_add_left _ _)) hD
  have inv : ∀ x, YMChain.Pos ratR ratO x → ratR.mul (invQ x) x = ratR.one := fun x hx => (ratR.mul_comm _ _).trans (mul_invQ x hx.2)
  rw [n1 D w l i2 hx] at hb
  have r := X w l w0 (u0 D w l i1 w0 hx) χ C hC o zz
    (fun c => invQ (d c)) (invQ ρ) ρ RpTwist.hf RpTwist.hf2 RpTwist.hf_nn B B0 d
    (fun c => (SphPos.inv_pos _ (hP c)).1) (fun c => inv _ (hP c)) (SphPos.inv_pos _ hρ).1 (inv _ hρ) H (by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ RpTwist.hf_nn (to_sub ratR ratO _ _ hb)) ?_
      unfold CrossLoc.Bp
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

end CrossTwo
#print axioms CrossTwo.low
#print axioms CrossTwo.up
#print axioms CrossTwo.lossZ
#print axioms CrossTwo.box
