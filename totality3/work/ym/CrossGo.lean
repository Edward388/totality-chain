/-
  ym/CrossGo — T45, CL1-b3 (Band0, region of BandP, step 47m-10i): the loss of the box from the cross ratio of the first steps at good points.
  A = V^(a+1) is the kernel of the first steps, χ marks the good points, C is a division of the points into N cells with a point o_c and a point z_c for each cell.
    Cr       for y in the cell c and z, both good: A(y,z_c) A(o_c,z) ≤ ρ A(y,z) A(o_c,z_c) and A(y,z) A(o_c,z_c) ≤ ρ A(y,z_c) A(o_c,z)
    low up   then u_c(y) = A(y,z_c), W_c(z) = A(o_c,z) / (ρ A(o_c,z_c)) is a product kernel below A, and above A / ρ² at good points
    lossX    **Cr and eight times the closed paths which start at bad points at most all closed paths: (h t)² ≤ ρ⁸ N Σ Σ (V^(n+1))²**, h = 1/2
    box      **for the box: TN(n)² ≤ 4 ρ⁸ N TN(2 n + 1)**
  Factors of A which depend on one end only drop out of the cross ratio, and nothing is asked at bad points besides their probability, at one time and in the
  measure of the box itself.  OPEN for the box: Cr with N a power of the coupling and ρ bounded, and the probability of the bad points.
  Lean 4 core only, no axioms.
-/
import ym.CelMom

namespace CrossGo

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
open CelMom (T1 X)

section
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type}

/-- one at the good points -/
def Go (χ : A → Bool) (y : A) : R := cond (χ y) K.one K.zero
/-- one at the bad points -/
def Ba (χ : A → Bool) (y : A) : R := cond (χ y) K.zero K.one

/-- **the cross ratio (open for the box)** -/
def Cr (P : A → A → R) (χ : A → Bool) (C : List (List A)) (o zz : List A → A) (ρ : R) : Prop :=
  ∀ c, c ∈ C → ∀ y, y ∈ c → χ y = true → ∀ z, χ z = true →
    O.le (K.mul (P y (zz c)) (P (o c) z)) (K.mul ρ (K.mul (P y z) (P (o c) (zz c)))) ∧
    O.le (K.mul (P y z) (P (o c) (zz c))) (K.mul ρ (K.mul (P y (zz c)) (P (o c) z)))

variable (P : A → A → R) (P0 : ∀ x y, O.le K.zero (P x y)) (χ : A → Bool)

/-- the two factors of the product kernel -/
def u (z0 : A) (y : A) : R := K.mul (Go K χ y) (P y z0)
def W (o : A) (t : R) (z : A) : R := K.mul (Go K χ z) (K.mul (P o z) t)

theorem go_nn (h1 : O.le K.zero K.one) (y : A) : O.le K.zero (Go K χ y) := by
  unfold Go
  cases χ y with
  | true => exact h1
  | false => exact O.le_refl _

include P0 in
/-- **the product kernel lies below** -/
theorem low (o z0 y z : A) (κ r ρ : R) (κ0 : O.le K.zero κ) (r0 : O.le K.zero r) (hκ : K.mul κ (P o z0) = K.one) (hr : K.mul r ρ = K.one)
    (h : χ y = true → χ z = true → O.le (K.mul (P y z0) (P o z)) (K.mul ρ (K.mul (P y z) (P o z0)))) :
    O.le (K.mul (u K P χ z0 y) (W K P χ o (K.mul κ r) z)) (P y z) := by
  unfold u W Go
  cases hy : χ y with
  | false =>
    refine of_cert K O _ _ _ (P0 y z) ?_
    show K.add (P y z) (K.neg (K.mul (K.mul K.zero (P y z0)) (K.mul (cond (χ z) K.one K.zero) (K.mul (P o z) (K.mul κ r))))) = P y z
    generalize cond (χ z) K.one K.zero = s
    generalize P y z = x1
    generalize P y z0 = x2
    generalize P o z = x3
    lib_ring
  | true =>
    cases hz : χ z with
    | false =>
      refine of_cert K O _ _ _ (P0 y z) ?_
      show K.add (P y z) (K.neg (K.mul (K.mul K.one (P y z0)) (K.mul K.zero (K.mul (P o z) (K.mul κ r))))) = P y z
      generalize P y z = x1
      generalize P y z0 = x2
      generalize P o z = x3
      lib_ring
    | true =>
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ κ0 r0) (to_sub K O _ _ (h hy hz))) ?_
      show K.add (P y z) (K.neg (K.mul (K.mul K.one (P y z0)) (K.mul K.one (K.mul (P o z) (K.mul κ r))))) = _
      refine Eq.trans (b := K.add (K.mul (K.mul (K.mul κ (P o z0)) (K.mul r ρ)) (P y z)) (K.neg (K.mul (K.mul K.one (P y z0)) (K.mul K.one (K.mul (P o z) (K.mul κ r)))))) ?_ ?_
      · rw [hκ, hr]
        generalize P y z = x1
        generalize P y z0 = x2
        generalize P o z = x3
        lib_ring
      · generalize P y z = x1
        generalize P y z0 = x2
        generalize P o z = x3
        generalize P o z0 = x4
        lib_ring

/-- **and not far below at the good points** -/
theorem up (o z0 y z : A) (κ r ρ : R) (κ0 : O.le K.zero κ) (hκ : K.mul κ (P o z0) = K.one) (hr : K.mul r ρ = K.one)
    (h : χ y = true → χ z = true → O.le (K.mul (P y z) (P o z0)) (K.mul ρ (K.mul (P y z0) (P o z)))) :
    O.le (K.mul (K.mul (Go K χ y) (Go K χ z)) (P y z)) (K.mul (K.mul (K.mul ρ ρ) (u K P χ z0 y)) (W K P χ o (K.mul κ r) z)) := by
  unfold u W Go
  cases hy : χ y with
  | false =>
    refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
    show K.add (K.mul (K.mul (K.mul ρ ρ) (K.mul K.zero (P y z0))) (K.mul (cond (χ z) K.one K.zero) (K.mul (P o z) (K.mul κ r)))) (K.neg (K.mul (K.mul K.zero (cond (χ z) K.one K.zero)) (P y z))) = K.zero
    generalize cond (χ z) K.one K.zero = s
    generalize P y z = x1
    generalize P y z0 = x2
    generalize P o z = x3
    lib_ring
  | true =>
    cases hz : χ z with
    | false =>
      refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
      show K.add (K.mul (K.mul (K.mul ρ ρ) (K.mul K.one (P y z0))) (K.mul K.zero (K.mul (P o z) (K.mul κ r)))) (K.neg (K.mul (K.mul K.one K.zero) (P y z))) = K.zero
      generalize P y z = x1
      generalize P y z0 = x2
      generalize P o z = x3
      lib_ring
    | true =>
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ κ0 (to_sub K O _ _ (h hy hz))) ?_
      show K.add (K.mul (K.mul (K.mul ρ ρ) (K.mul K.one (P y z0))) (K.mul K.one (K.mul (P o z) (K.mul κ r)))) (K.neg (K.mul (K.mul K.one K.one) (P y z))) = _
      refine Eq.trans (b := K.add (K.mul (K.mul r ρ) (K.mul (K.mul ρ κ) (K.mul (P y z0) (P o z)))) (K.neg (K.mul (K.mul κ (P o z0)) (P y z)))) ?_ ?_
      · rw [hκ]
        generalize P y z = x1
        generalize P y z0 = x2
        generalize P o z = x3
        lib_ring
      · rw [hr]
        generalize P y z = x1
        generalize P y z0 = x2
        generalize P o z = x3
        generalize P o z0 = x4
        lib_ring

/-- the paths which are dropped -/
theorem bad (h1 : O.le K.zero K.one) (y z z' : A) : O.le K.one (K.add (K.mul (K.mul (Go K χ y) (Go K χ z)) (K.mul (Go K χ y) (Go K χ z'))) (K.add (K.add (Ba K χ y) (Ba K χ z)) (K.add (Ba K χ y) (Ba K χ z')))) := by
  have h2 := nn_add K O _ _ h1 h1
  have h3 := nn_add K O _ _ h2 h1
  unfold Go Ba
  cases χ y with
  | true =>
    cases χ z with
    | true =>
      cases χ z' with
      | true => exact of_cert K O _ _ _ (O.le_refl K.zero) (by dsimp only [cond]; lib_ring)
      | false => exact of_cert K O _ _ _ (O.le_refl K.zero) (by dsimp only [cond]; lib_ring)
    | false =>
      cases χ z' with
      | true => exact of_cert K O _ _ _ (O.le_refl K.zero) (by dsimp only [cond]; lib_ring)
      | false => exact of_cert K O _ _ _ h1 (by dsimp only [cond]; lib_ring)
  | false =>
    cases χ z with
    | true =>
      cases χ z' with
      | true => exact of_cert K O _ _ _ h1 (by dsimp only [cond]; lib_ring)
      | false => exact of_cert K O _ _ _ h2 (by dsimp only [cond]; lib_ring)
    | false =>
      cases χ z' with
      | true => exact of_cert K O _ _ _ h2 (by dsimp only [cond]; lib_ring)
      | false => exact of_cert K O _ _ _ h3 (by dsimp only [cond]; lib_ring)

variable (w : A → R) (l : List A) (V : A → A → R)

/-- **the loss from the cross ratio** -/
theorem lossX (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (sV : ∀ x y, V x y = V y x) (a m : Nat)
    (C : List (List A)) (hC : li (fun c => c) C = l) (o zz : List A → A) (κ : List A → R) (r ρ h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (κ0 : ∀ c, O.le K.zero (κ c)) (hκ : ∀ c, K.mul (κ c) (pow K w V l a (o c) (zz c)) = K.one) (r0 : O.le K.zero r) (hr : K.mul r ρ = K.one)
    (H : Cr K O (pow K w V l a) χ C o zz ρ)
    (hb : O.le (K.add (K.add (T1 K w l V (Ba K χ) (a + (m + a + 1) + 1)) (T1 K w l V (Ba K χ) (a + (m + a + 1) + 1))) (K.add (T1 K w l V (Ba K χ) (a + (m + a + 1) + 1)) (T1 K w l V (Ba K χ) (a + (m + a + 1) + 1))))
      (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p)))) :
    O.le (K.mul (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p))) (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p))))
      (K.mul (K.mul (K.mul (K.mul (K.mul ρ ρ) (K.mul ρ ρ)) (K.mul (K.mul ρ ρ) (K.mul ρ ρ))) (cN K C.length))
        (I K w l (fun p => I K w l (fun q => K.mul (pow K w V l (a + (m + a + 1) + 1) p q) (pow K w V l (a + (m + a + 1) + 1) p q))))) := by
  have Pn := PathShift.pow_nn K O w V l w0 V0
  have M0 : ∀ z z', O.le K.zero (Md K w l V m z z') := fun z z' => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 z) (Pn m z z')) (w0 z')
  have g0 := go_nn K O χ h1
  have lw : ∀ c, c ∈ C → ∀ y, y ∈ c → ∀ z, O.le (K.mul (u K (pow K w V l a) χ (zz c) y) (W K (pow K w V l a) χ (o c) (K.mul (κ c) r) z)) (pow K w V l a y z) := fun c hc y hy z =>
    low K O (pow K w V l a) (Pn a) χ (o c) (zz c) y z (κ c) r ρ (κ0 c) r0 (hκ c) hr (fun gy gz => (H c hc y hy gy z gz).1)
  have uw : ∀ c, c ∈ C → ∀ y, y ∈ c → ∀ z, O.le (K.mul (K.mul (Go K χ y) (Go K χ z)) (pow K w V l a y z))
      (K.mul (K.mul (K.mul ρ ρ) (u K (pow K w V l a) χ (zz c) y)) (W K (pow K w V l a) χ (o c) (K.mul (κ c) r) z)) := fun c hc y hy z =>
    up K O (pow K w V l a) χ (o c) (zz c) y z (κ c) r ρ (κ0 c) (hκ c) hr (fun gy gz => (H c hc y hy gy z gz).2)
  have u0 : ∀ (c : List A) y, O.le K.zero (u K (pow K w V l a) χ (zz c) y) := fun c y => O.mul_nonneg _ _ (g0 y) (Pn a _ _)
  have W0 : ∀ (c : List A) z, O.le K.zero (W K (pow K w V l a) χ (o c) (K.mul (κ c) r) z) := fun c z => O.mul_nonneg _ _ (g0 z) (O.mul_nonneg _ _ (Pn a _ _) (O.mul_nonneg _ _ (κ0 c) r0))
  have eh : K.add K.one (K.neg h) = h := by
    rw [← hh]
    lib_ring
  have T0 : O.le K.zero (tr K w (pow K w V l (a + (m + a + 1) + 1)) l) := sm_nn K O _ _ (fun p _ => O.mul_nonneg _ _ (w0 p) (Pn _ p p))
  have eB := CelMom.mom K w l V sV a m (Ba K χ)
  have et := BoxCel.thr K w l V sV a m
  rw [← BoxCel.hs_I]
  change O.le (K.mul (K.mul h (tr K w (pow K w V l (a + (m + a + 1) + 1)) l)) (K.mul h (tr K w (pow K w V l (a + (m + a + 1) + 1)) l))) _
  change O.le _ (K.mul h (tr K w (pow K w V l (a + (m + a + 1) + 1)) l)) at hb
  generalize a + (m + a + 1) + 1 = n at hb T0 eB et ⊢
  have z := FibCel.cells K O h1 w w0 (pow K w V l n) C (fun c => u K (pow K w V l a) χ (zz c))
    (fun c => mk3 K l (Md K w l V m) (W K (pow K w V l a) χ (o c) (K.mul (κ c) r)) (W K (pow K w V l a) χ (o c) (K.mul (κ c) r)))
    (fun _ y => FibAve.gm K l (Md K w l V m) (pow K w V l a) (fun y z => K.add (Ba K χ y) (Ba K χ z)) y) (K.mul (K.mul ρ ρ) (K.mul ρ ρ)) h
    (TwistGap.sq0 K O _) (fun c => FibPro.mk_nn K O l _ M0 _ _ (W0 c) (W0 c)) u0
    (fun c hc y hy y' hy' => by
      show O.le (K.mul (K.mul (u K (pow K w V l a) χ (zz c) y) (u K (pow K w V l a) χ (zz c) y')) _) (pow K w V l n y y')
      rw [et y y', ← FibOne.val K l (Md K w l V m) _ (u K (pow K w V l a) χ (zz c) y) (u K (pow K w V l a) χ (zz c) y')]
      exact FibOne.mono K O l _ M0 _ _ _ _ (fun z => O.mul_nonneg _ _ (u0 c y) (W0 c z)) (fun z => O.mul_nonneg _ _ (u0 c y') (W0 c z)) (lw c hc y hy) (lw c hc y' hy'))
    (fun c hc y hy => by
      have s0 : ∀ z, O.le K.zero (K.mul (K.mul (Go K χ y) (Go K χ z)) (pow K w V l a y z)) := fun z => O.mul_nonneg _ _ (O.mul_nonneg _ _ (g0 y) (g0 z)) (Pn a y z)
      have p := FibOne.mono K O l _ M0 _ _ _ _ s0 s0 (uw c hc y hy) (uw c hc y hy)
      rw [FibOne.val K l (Md K w l V m) _ (K.mul (K.mul ρ ρ) (u K (pow K w V l a) χ (zz c) y)) (K.mul (K.mul ρ ρ) (u K (pow K w V l a) χ (zz c) y))] at p
      have q := FibAve.two K O l (fun z z' => K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (pow K w V l a y z'))
        (fun z z' => K.mul (K.mul (K.mul (K.mul (Go K χ y) (Go K χ z)) (pow K w V l a y z)) (Md K w l V m z z')) (K.mul (K.mul (Go K χ y) (Go K χ z')) (pow K w V l a y z')))
        (fun z z' => K.mul (K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (pow K w V l a y z')) (K.add (K.add (Ba K χ y) (Ba K χ z)) (K.add (Ba K χ y) (Ba K χ z')))) K.one
        (fun z z' => by
          refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (Pn a y z) (M0 z z')) (Pn a y z')) (to_sub K O _ _ (bad K O χ h1 y z z'))) ?_
          generalize pow K w V l a y z = x1
          generalize pow K w V l a y z' = x2
          generalize Md K w l V m z z' = x3
          generalize Go K χ y = x4
          generalize Go K χ z = x5
          generalize Go K χ z' = x6
          generalize Ba K χ y = x7
          generalize Ba K χ z = x8
          generalize Ba K χ z' = x9
          lib_ring)
      rw [et y y]
      refine O.le_trans _ _ _ q (of_cert K O _ _ _ (to_sub K O _ _ p) ?_)
      show K.add (K.add (K.mul (K.mul (K.mul ρ ρ) (K.mul ρ ρ)) (K.mul (K.mul (u K (pow K w V l a) χ (zz c) y) (u K (pow K w V l a) χ (zz c) y))
          (mk3 K l (Md K w l V m) (W K (pow K w V l a) χ (o c) (K.mul (κ c) r)) (W K (pow K w V l a) χ (o c) (K.mul (κ c) r)))))
          (FibAve.gm K l (Md K w l V m) (pow K w V l a) (fun y z => K.add (Ba K χ y) (Ba K χ z)) y))
        (K.neg (K.add (mk3 K l (Md K w l V m) (fun z => K.mul (K.mul (Go K χ y) (Go K χ z)) (pow K w V l a y z)) (fun z => K.mul (K.mul (Go K χ y) (Go K χ z)) (pow K w V l a y z)))
          (K.mul K.one (FibAve.gm K l (Md K w l V m) (pow K w V l a) (fun y z => K.add (Ba K χ y) (Ba K χ z)) y)))) = _
      generalize mk3 K l (Md K w l V m) (W K (pow K w V l a) χ (o c) (K.mul (κ c) r)) (W K (pow K w V l a) χ (o c) (K.mul (κ c) r)) = x1
      generalize mk3 K l (Md K w l V m) (fun z => K.mul (K.mul (Go K χ y) (Go K χ z)) (pow K w V l a y z)) (fun z => K.mul (K.mul (Go K χ y) (Go K χ z)) (pow K w V l a y z)) = x2
      generalize FibAve.gm K l (Md K w l V m) (pow K w V l a) (fun y z => K.add (Ba K χ y) (Ba K χ z)) y = x3
      generalize u K (pow K w V l a) χ (zz c) y = x4
      lib_ring)
    (by
      rw [← CelMom.sm_li K (fun y => K.mul (w y) (FibAve.gm K l (Md K w l V m) (pow K w V l a) (fun y z => K.add (Ba K χ y) (Ba K χ z)) y)) C, hC, eB]
      exact hb)
    (by
      rw [eh, hC]
      exact O.mul_nonneg _ _ h0 T0)
  rw [eh, hC] at z
  exact z
end

/-! ## the box -/

section
variable (L : Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (g : Q) (hg : ratO.le ratR.zero g)

/-- the bound -/
def Bd (ρ : Q) (N : Nat) (t : Q) : Q :=
  ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.mul ρ ρ) (ratR.mul ρ ρ)) (ratR.mul (ratR.mul ρ ρ) (ratR.mul ρ ρ))) (cN ratR N)) t

include hV hg in
/-- **the loss of the box from the cross ratio at good points** -/
theorem box (a q : Nat) : ∃ N1, ∀ j, ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → (∀ u, ratO.le ratR.zero (w u)) → Exa w l D →
    ∀ (C : List (List (SliceGp.Cf ratR (m + m + 3 + m)))), li (fun c => c) C = ln l (m + m + 3 + m) →
    ∀ (χ : SliceGp.Cf ratR (m + m + 3 + m) → Bool) (o zz : List (SliceGp.Cf ratR (m + m + 3 + m)) → SliceGp.Cf ratR (m + m + 3 + m)) (ρ : Q), YMChain.Pos ratR ratO ρ →
    (∀ c, YMChain.Pos ratR ratO (pow ratR (wn w (m + m + 3 + m)) (U L m g (N1 + j)) (ln l (m + m + 3 + m)) a (o c) (zz c))) →
    Cr ratR ratO (pow ratR (wn w (m + m + 3 + m)) (U L m g (N1 + j)) (ln l (m + m + 3 + m)) a) χ C o zz ρ →
    ratO.le (CelMom.e8 (T1 ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g (N1 + j)) (Ba ratR χ) (a + (q + a + 1) + 1))) (TN L g (N1 + j) (a + (q + a + 1) + 1)) →
    ratO.le (ratR.mul (TN L g (N1 + j) (a + (q + a + 1) + 1)) (TN L g (N1 + j) (a + (q + a + 1) + 1)))
      (ratR.add (ratR.add (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))) (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))))
        (ratR.add (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))) (Bd ρ C.length (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))))) := by
  obtain ⟨N1, hu⟩ := BoxCel.u_nn L m hV g hg
  refine ⟨N1, fun j => ?_⟩
  obtain ⟨Du, u0⟩ := hu j
  generalize N1 + j = N at u0 ⊢
  have X := fun (w : Un ratR → Q) (l : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w u)) (hU : ∀ x y, ratO.le ratR.zero (U L m g N x y)) (χ : SliceGp.Cf ratR (m + m + 3 + m) → Bool) =>
    lossX ratR ratO χ (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) (GaussPos.one_nn ratR ratO) (wn_nn w w0 (m + m + 3 + m)) hU (LossOrd.u_sy L m hV g N) a q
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
    (fun c => invQ (pow ratR (wn w (m + m + 3 + m)) (U L m g N) (ln l (m + m + 3 + m)) a (o c) (zz c))) (invQ ρ) ρ RpTwist.hf RpTwist.hf2 RpTwist.hf_nn
    (fun c => (SphPos.inv_pos _ (hP c)).1) (fun c => inv _ (hP c)) (SphPos.inv_pos _ hρ).1 (inv _ hρ) H (by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ RpTwist.hf_nn (to_sub ratR ratO _ _ hb)) ?_
      generalize T1 ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) (Ba ratR χ) n = x1
      generalize I ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (fun p => pow ratR (wn w (m + m + 3 + m)) (U L m g N) (ln l (m + m + 3 + m)) n p p) = x2
      refine Eq.trans (b := ratR.add (ratR.mul RpTwist.hf x2) (ratR.neg (ratR.mul (ratR.add RpTwist.hf RpTwist.hf) (ratR.add (ratR.add x1 x1) (ratR.add x1 x1))))) ?_ ?_
      · rw [RpTwist.hf2]
        generalize RpTwist.hf = s
        lib_ring
      · unfold CelMom.e8
        generalize RpTwist.hf = s
        lib_ring)
  rw [LossOrd.hs_tr (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) n (LossOrd.u_sy L m hV g N), ← n1 D w l i2 hx, ← n2 D w l i3 hx] at r
  exact CelMom.half_le RpTwist.hf _ _ RpTwist.hf2 r
end

end CrossGo
#print axioms CrossGo.go_nn
#print axioms CrossGo.low
#print axioms CrossGo.up
#print axioms CrossGo.bad
#print axioms CrossGo.lossX
#print axioms CrossGo.box
