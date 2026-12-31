/-
  ym/CutPair — T45, CL1-b3 (Band0, region of BandP, step 47m-11c): the kernel may be cut at any pairs of points, not only at bad points.
  U is any kernel with 0 ≤ U ≤ V.
    Ed k     the paths of k + 1 steps, each counted with the number of the steps on it which are cut (weight V - U)
    le_E     **V^(k+1)(x,y) ≤ U^(k+1)(x,y) + Ed k x y**
    count    **the closed paths of k + r + 2 steps with the weight Ed on the first k + 1 steps are (k + 1) times Tp = Σ Σ (V - U)(y,z) V^(k+r+1)(z,y)**
    lossP    the loss of ym/CrossTwo with the powers of U in the place of those of the kernel cut to the good points
    tp_le    **if V - U ≤ η at all pairs then Tp n ≤ η Σ Σ V^(n+1)(z,y)**
  So steps in which the holonomy moves much can be cut too, and the paths of U which start near a cell stay near it for a while (ym/ReachSwap).
  Lean 4 core only, no axioms.
-/
import ym.CrossTwo

namespace CutPair

open YMChain UVRec GaussSum CellLoss GroupMv PairCube CubeMono PolyInv
open HaarSum KerSum LibRat
open SU2Char (cN)
open FibOne (mk3)
open BoxCel (Md)
open BoxModes (li)
open CrossGo (Go go_nn)
open CrossTwo (Cr2 low up)

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type} (w : A → R) (l : List A) (V U : A → A → R)

/-- the paths counted with their cut steps -/
def Ed : Nat → A → A → R
  | 0 => fun x y => K.add (V x y) (K.neg (U x y))
  | k + 1 => fun x y => I K w l (fun z => K.add (K.mul (K.add (V x z) (K.neg (U x z))) (pow K w V l k z y)) (K.mul (V x z) (Ed k z y)))

/-- the closed paths whose first step is cut -/
def Tp (n : Nat) : R := I K w l (fun y => I K w l (fun z => K.mul (K.add (V y z) (K.neg (U y z))) (pow K w V l n z y)))

theorem ed_nn (UV : ∀ x y, O.le (U x y) (V x y)) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) : ∀ k x y, O.le K.zero (Ed K w l V U k x y)
  | 0, x, y => to_sub K O _ _ (UV x y)
  | k + 1, x, y => I_nn K O w l w0 _ (fun z => nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (UV x z)) (PathShift.pow_nn K O w V l w0 V0 k z y)) (O.mul_nonneg _ _ (V0 x z) (ed_nn UV w0 V0 k z y)))

/-- the powers of the smaller kernel lie below -/
theorem u_le (U0 : ∀ x y, O.le K.zero (U x y)) (UV : ∀ x y, O.le (U x y) (V x y)) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) :
    ∀ n x y, O.le (pow K w U l n x y) (pow K w V l n x y)
  | 0, x, y => UV x y
  | n + 1, x, y => I_mo K O w l w0 _ _ (fun z => TwGroup.mul2 K O _ _ _ _ (U0 x z) (PathShift.pow_nn K O w U l w0 U0 n z y) (UV x z) (u_le U0 UV w0 V0 n z y))

/-- **the paths which are cut** -/
theorem le_E (U0 : ∀ x y, O.le K.zero (U x y)) (UV : ∀ x y, O.le (U x y) (V x y)) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) :
    ∀ k x y, O.le (pow K w V l k x y) (K.add (pow K w U l k x y) (Ed K w l V U k x y))
  | 0, x, y => R2aAbs.leq K O _ _ (by
    show V x y = K.add (U x y) (K.add (V x y) (K.neg (U x y)))
    lib_ring)
  | k + 1, x, y => by
    show O.le (I K w l (fun z => K.mul (V x z) (pow K w V l k z y))) (K.add (I K w l (fun z => K.mul (U x z) (pow K w U l k z y)))
      (I K w l (fun z => K.add (K.mul (K.add (V x z) (K.neg (U x z))) (pow K w V l k z y)) (K.mul (V x z) (Ed K w l V U k z y)))))
    rw [← I_ad]
    refine I_mo K O w l w0 _ _ (fun z => ?_)
    have a := O.mul_nonneg _ _ (U0 x z) (to_sub K O _ _ (le_E U0 UV w0 V0 k z y))
    have b := O.mul_nonneg _ _ (to_sub K O _ _ (UV x z)) (ed_nn K O w l V U UV w0 V0 k z y)
    refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
    generalize U x z = x1
    generalize V x z = x2
    generalize pow K w U l k z y = x3
    generalize pow K w V l k z y = x4
    generalize Ed K w l V U k z y = x5
    lib_ring

/-- **the number of the cut paths** -/
theorem count : ∀ k r, I K w l (fun y => I K w l (fun z => K.mul (Ed K w l V U k y z) (pow K w V l r z y))) = K.mul (cN K (k + 1)) (Tp K w l V U (k + r))
  | 0, r => by
    rw [show (0 + r : Nat) = r by rw [Nat.zero_add]]
    show Tp K w l V U r = K.mul (K.add K.one K.zero) (Tp K w l V U r)
    generalize Tp K w l V U r = s
    lib_ring
  | k + 1, r => by
    have e : ∀ y z, K.mul (Ed K w l V U (k + 1) y z) (pow K w V l r z y) =
        K.add (I K w l (fun u => K.mul (K.add (V y u) (K.neg (U y u))) (K.mul (pow K w V l k u z) (pow K w V l r z y)))) (I K w l (fun u => K.mul (Ed K w l V U k u z) (K.mul (pow K w V l r z y) (V y u)))) := fun y z => by
      show K.mul (I K w l (fun u => K.add (K.mul (K.add (V y u) (K.neg (U y u))) (pow K w V l k u z)) (K.mul (V y u) (Ed K w l V U k u z)))) (pow K w V l r z y) = _
      rw [K.mul_comm, ← I_c, ← I_ad]
      refine I_cg K w l _ _ (fun u => ?_)
      generalize V y u = x1
      generalize U y u = x2
      generalize pow K w V l k u z = x3
      generalize Ed K w l V U k u z = x4
      generalize pow K w V l r z y = x5
      lib_ring
    rw [I_cg K w l _ _ (fun y => (I_cg K w l _ _ (e y)).trans (I_ad K w l _ _)), I_ad]
    have p : ∀ y, I K w l (fun z => I K w l (fun u => K.mul (K.add (V y u) (K.neg (U y u))) (K.mul (pow K w V l k u z) (pow K w V l r z y)))) =
        I K w l (fun u => K.mul (K.add (V y u) (K.neg (U y u))) (pow K w V l (k + r + 1) u y)) := fun y => by
      rw [I_sw K w l (fun z u => K.mul (K.add (V y u) (K.neg (U y u))) (K.mul (pow K w V l k u z) (pow K w V l r z y)))]
      refine I_cg K w l _ _ (fun u => ?_)
      rw [I_c, ← PowSym.sg K w l V r k u y]
    have q : I K w l (fun y => I K w l (fun z => I K w l (fun u => K.mul (Ed K w l V U k u z) (K.mul (pow K w V l r z y) (V y u))))) =
        I K w l (fun u => I K w l (fun z => K.mul (Ed K w l V U k u z) (pow K w V l (r + 1) z u))) := by
      rw [I_cg K w l _ _ (fun y => I_sw K w l (fun z u => K.mul (Ed K w l V U k u z) (K.mul (pow K w V l r z y) (V y u)))),
        I_sw K w l (fun y u => I K w l (fun z => K.mul (Ed K w l V U k u z) (K.mul (pow K w V l r z y) (V y u))))]
      refine I_cg K w l _ _ (fun u => ?_)
      rw [I_sw K w l (fun y z => K.mul (Ed K w l V U k u z) (K.mul (pow K w V l r z y) (V y u)))]
      refine I_cg K w l _ _ (fun z => ?_)
      rw [I_c]
      exact congrArg (K.mul (Ed K w l V U k u z)) (PowSym.sg K w l V 0 r z u).symm
    rw [I_cg K w l _ _ p, q, count k (r + 1), show k + 1 + r = k + r + 1 by lib_nat, show k + (r + 1) = k + r + 1 by lib_nat]
    show K.add (Tp K w l V U (k + r + 1)) (K.mul (cN K (k + 1)) (Tp K w l V U (k + r + 1))) = K.mul (K.add K.one (cN K (k + 1))) (Tp K w l V U (k + r + 1))
    generalize Tp K w l V U (k + r + 1) = s
    generalize cN K (k + 1) = s'
    lib_ring

/-- **a bound of the cut steps** -/
theorem tp_le (η : R) (h : ∀ x y, O.le (K.add (V x y) (K.neg (U x y))) η) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (n : Nat) :
    O.le (Tp K w l V U n) (K.mul η (I K w l (fun y => I K w l (fun z => pow K w V l n z y)))) := by
  unfold Tp
  rw [← I_c]
  refine I_mo K O w l w0 _ _ (fun y => ?_)
  rw [← I_c]
  refine I_mo K O w l w0 _ _ (fun z => ?_)
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (h y z)) (PathShift.pow_nn K O w V l w0 V0 n z y)) ?_
  generalize pow K w V l n z y = x1
  lib_ring

/-- the paths with a step which is cut among the first ones -/
def Dy (a m : Nat) (y : A) : R := mk3 K l (Md K w l V m) (Ed K w l V U a y) (pow K w V l a y)

/-- their number -/
theorem dy_sum (sV : ∀ x y, V x y = V y x) (a m : Nat) : sm K (fun y => K.mul (w y) (Dy K w l V U a m y)) l = K.mul (cN K (a + 1)) (Tp K w l V U (a + (m + a + 1))) := by
  rw [← count K w l V U a (m + a + 1)]
  refine sm_cg K _ _ (fun y => congrArg (K.mul (w y)) ?_) l
  refine sm_cg K _ _ (fun z => ?_) l
  dsimp only
  rw [PowSym.sg K w l V a m z y]
  refine Eq.trans ?_ (sm_sc K (K.mul (w z) (Ed K w l V U a y z)) (fun z' => K.mul (w z') (K.mul (pow K w V l m z z') (pow K w V l a z' y))) l |>.trans ?_)
  · refine sm_cg K _ _ (fun z' => ?_) l
    rw [PowSym.sy K w l V sV a z' y]
    show K.mul (K.mul (Ed K w l V U a y z) (K.mul (K.mul (w z) (pow K w V l m z z')) (w z'))) (pow K w V l a y z') = _
    generalize Ed K w l V U a y z = x1
    generalize w z = x2
    generalize w z' = x3
    generalize pow K w V l m z z' = x4
    generalize pow K w V l a y z' = x5
    lib_ring
  · show K.mul (K.mul (w z) (Ed K w l V U a y z)) (I K w l (fun z' => K.mul (pow K w V l m z z') (pow K w V l a z' y))) = _
    generalize I K w l (fun z' => K.mul (pow K w V l m z z') (pow K w V l a z' y)) = x1
    generalize w z = x2
    generalize Ed K w l V U a y z = x3
    lib_ring

/-- **the closed paths and the cut closed paths** -/
theorem split (U0 : ∀ x y, O.le K.zero (U x y)) (UV : ∀ x y, O.le (U x y) (V x y)) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (sV : ∀ x y, V x y = V y x) (a m : Nat) (y : A) :
    O.le (mk3 K l (Md K w l V m) (pow K w V l a y) (pow K w V l a y))
      (K.add (mk3 K l (Md K w l V m) (pow K w U l a y) (pow K w U l a y)) (K.add (Dy K w l V U a m y) (Dy K w l V U a m y))) := by
  have Pn := PathShift.pow_nn K O w V l w0 V0
  have Pc := PathShift.pow_nn K O w U l w0 U0
  have M0 : ∀ z z', O.le K.zero (Md K w l V m z z') := fun z z' => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 z) (Pn m z z')) (w0 z')
  have E0 := ed_nn K O w l V U UV w0 V0 a y
  have le := le_E K O w l V U U0 UV w0 V0 a y
  have lo := u_le K O w l V U U0 UV w0 V0 a y
  have q := FibAve.two K O l (fun z z' => K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (pow K w V l a y z'))
    (fun z z' => K.mul (K.mul (pow K w U l a y z) (Md K w l V m z z')) (pow K w U l a y z'))
    (fun z z' => K.add (K.mul (K.mul (Ed K w l V U a y z) (Md K w l V m z z')) (pow K w V l a y z')) (K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (Ed K w l V U a y z'))) K.one
    (fun z z' => by
      have c1 := O.mul_nonneg _ _ (M0 z z') (O.mul_nonneg _ _ (to_sub K O _ _ (le z)) (Pn a y z'))
      have c2 := O.mul_nonneg _ _ (M0 z z') (O.mul_nonneg _ _ (Pc a y z) (to_sub K O _ _ (le z')))
      have c3 := O.mul_nonneg _ _ (M0 z z') (O.mul_nonneg _ _ (to_sub K O _ _ (lo z)) (E0 z'))
      refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ c1 c2) c3) ?_
      generalize pow K w V l a y z = x1
      generalize pow K w V l a y z' = x2
      generalize pow K w U l a y z = x3
      generalize pow K w U l a y z' = x4
      generalize Ed K w l V U a y z = x5
      generalize Ed K w l V U a y z' = x6
      generalize Md K w l V m z z' = x7
      lib_ring)
  refine O.le_trans _ _ _ q (R2aAbs.leq K O _ _ ?_)
  have s : sm K (fun z => sm K (fun z' => K.add (K.mul (K.mul (Ed K w l V U a y z) (Md K w l V m z z')) (pow K w V l a y z')) (K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (Ed K w l V U a y z'))) l) l =
      K.add (Dy K w l V U a m y) (mk3 K l (Md K w l V m) (pow K w V l a y) (Ed K w l V U a y)) := by
    refine (sm_cg K _ _ (fun z => sm_ad K (fun z' => K.mul (K.mul (Ed K w l V U a y z) (Md K w l V m z z')) (pow K w V l a y z')) (fun z' => K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (Ed K w l V U a y z')) l) l).trans ?_
    exact sm_ad K (fun z => sm K (fun z' => K.mul (K.mul (Ed K w l V U a y z) (Md K w l V m z z')) (pow K w V l a y z')) l) (fun z => sm K (fun z' => K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (Ed K w l V U a y z')) l) l
  rw [s, FibPro.mk_sy K l (Md K w l V m) (CelMom.md_sy K w l V m sV) (pow K w V l a y) (Ed K w l V U a y), K.one_mul]
  rfl


section
variable (χ : A → Bool)

/-- the powers carry the factor of the first point -/
theorem ab1 (g1 : ∀ x y, K.mul (Go K χ x) (U x y) = U x y) : ∀ n x y, K.mul (Go K χ x) (pow K w U l n x y) = pow K w U l n x y
  | 0, x, y => g1 x y
  | n + 1, x, y => by
    rw [PowSym.pow_s, ← I_c]
    refine I_cg K w l _ _ (fun z => ?_)
    rw [← K.mul_assoc, g1]

/-- and of the last one -/
theorem ab2 (g2 : ∀ x y, K.mul (U x y) (Go K χ y) = U x y) : ∀ n x y, K.mul (pow K w U l n x y) (Go K χ y) = pow K w U l n x y
  | 0, x, y => g2 x y
  | n + 1, x, y => by
    rw [PowSym.pow_s, K.mul_comm, ← I_c]
    refine I_cg K w l _ _ (fun z => ?_)
    refine Eq.trans (b := K.mul (U x z) (K.mul (pow K w U l n z y) (Go K χ y))) ?_ (by rw [ab2 g2 n z y])
    generalize pow K w U l n z y = x1
    generalize U x z = x2
    generalize Go K χ y = x3
    lib_ring

/-- **the loss from two inequalities, with any cut** -/
theorem lossP (h1 : O.le K.zero K.one) (U0 : ∀ x y, O.le K.zero (U x y)) (UV : ∀ x y, O.le (U x y) (V x y))
    (g1 : ∀ x y, K.mul (Go K χ x) (U x y) = U x y) (g2 : ∀ x y, K.mul (U x y) (Go K χ y) = U x y) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (sV : ∀ x y, V x y = V y x) (a m : Nat)
    (C : List (List A)) (hC : li (fun c => c) C = l) (o zz : List A → A) (κ : List A → R) (r ρ h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (B : A → A → R) (B0 : ∀ x y, O.le K.zero (B x y)) (d : List A → R) (κ0 : ∀ c, O.le K.zero (κ c)) (hκ : ∀ c, K.mul (κ c) (d c) = K.one) (r0 : O.le K.zero r) (hr : K.mul r ρ = K.one)
    (H : Cr2 K O (pow K w U l a) (pow K w V l a) B χ C o zz d ρ)
    (hb : O.le (K.add (K.mul (cN K (a + 1)) (Tp K w l V U (a + (m + a + 1)))) (K.mul (cN K (a + 1)) (Tp K w l V U (a + (m + a + 1)))))
      (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p)))) :
    O.le (K.mul (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p))) (K.mul h (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p))))
      (K.mul (K.mul (K.mul (K.mul (K.mul ρ ρ) (K.mul ρ ρ)) (K.mul (K.mul ρ ρ) (K.mul ρ ρ))) (cN K C.length))
        (I K w l (fun p => I K w l (fun q => K.mul (pow K w V l (a + (m + a + 1) + 1) p q) (pow K w V l (a + (m + a + 1) + 1) p q))))) := by
  have Pn := PathShift.pow_nn K O w V l w0 V0
  have Pc := PathShift.pow_nn K O w U l w0 U0
  have M0 : ∀ z z', O.le K.zero (Md K w l V m z z') := fun z z' => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 z) (Pn m z z')) (w0 z')
  have g0 := go_nn K O χ h1
  have lw : ∀ c, c ∈ C → ∀ y, y ∈ c → ∀ z, O.le (K.mul (CrossGo.u K B χ (zz c) y) (CrossGo.W K B χ (o c) (K.mul (κ c) r) z)) (pow K w V l a y z) := fun c hc y hy z =>
    low K O χ y z (B y (zz c)) (B (o c) z) (pow K w V l a y z) (d c) (κ c) r ρ (Pn a y z) (κ0 c) r0 (hκ c) hr (fun gy gz => (H c hc y hy gy z gz).1)
  have uw : ∀ c, c ∈ C → ∀ y, y ∈ c → ∀ z, O.le (pow K w U l a y z)
      (K.mul (K.mul (K.mul ρ ρ) (CrossGo.u K B χ (zz c) y)) (CrossGo.W K B χ (o c) (K.mul (κ c) r) z)) := fun c hc y hy z => by
    have t := up K O χ y z (B y (zz c)) (B (o c) z) (pow K w U l a y z) (d c) (κ c) r ρ (κ0 c) (hκ c) hr (fun gy gz => (H c hc y hy gy z gz).2)
    have e : K.mul (K.mul (Go K χ y) (Go K χ z)) (pow K w U l a y z) = pow K w U l a y z := by
      refine Eq.trans (b := K.mul (K.mul (Go K χ y) (pow K w U l a y z)) (Go K χ z)) ?_ (by rw [ab1 K w l U χ g1, ab2 K w l U χ g2])
      generalize Go K χ y = x1
      generalize Go K χ z = x2
      generalize pow K w U l a y z = x3
      lib_ring
    rw [e] at t
    exact t
  have u0 : ∀ (c : List A) y, O.le K.zero (CrossGo.u K B χ (zz c) y) := fun c y => O.mul_nonneg _ _ (g0 y) (B0 _ _)
  have W0 : ∀ (c : List A) z, O.le K.zero (CrossGo.W K B χ (o c) (K.mul (κ c) r) z) := fun c z => O.mul_nonneg _ _ (g0 z) (O.mul_nonneg _ _ (B0 _ _) (O.mul_nonneg _ _ (κ0 c) r0))
  have eh : K.add K.one (K.neg h) = h := by
    rw [← hh]
    lib_ring
  have T0 : O.le K.zero (tr K w (pow K w V l (a + (m + a + 1) + 1)) l) := sm_nn K O _ _ (fun p _ => O.mul_nonneg _ _ (w0 p) (Pn _ p p))
  have eB := dy_sum K w l V U sV a m
  have et := BoxCel.thr K w l V sV a m
  rw [← BoxCel.hs_I]
  change O.le (K.mul (K.mul h (tr K w (pow K w V l (a + (m + a + 1) + 1)) l)) (K.mul h (tr K w (pow K w V l (a + (m + a + 1) + 1)) l))) _
  change O.le _ (K.mul h (tr K w (pow K w V l (a + (m + a + 1) + 1)) l)) at hb
  generalize Tp K w l V U (a + (m + a + 1)) = tp at hb eB
  generalize a + (m + a + 1) + 1 = n at hb T0 et ⊢
  have z := FibCel.cells K O h1 w w0 (pow K w V l n) C (fun c => CrossGo.u K B χ (zz c))
    (fun c => mk3 K l (Md K w l V m) (CrossGo.W K B χ (o c) (K.mul (κ c) r)) (CrossGo.W K B χ (o c) (K.mul (κ c) r)))
    (fun _ y => K.add (Dy K w l V U a m y) (Dy K w l V U a m y)) (K.mul (K.mul ρ ρ) (K.mul ρ ρ)) h
    (TwistGap.sq0 K O _) (fun c => FibPro.mk_nn K O l _ M0 _ _ (W0 c) (W0 c)) u0
    (fun c hc y hy y' hy' => by
      show O.le (K.mul (K.mul (CrossGo.u K B χ (zz c) y) (CrossGo.u K B χ (zz c) y')) _) (pow K w V l n y y')
      rw [et y y', ← FibOne.val K l (Md K w l V m) _ (CrossGo.u K B χ (zz c) y) (CrossGo.u K B χ (zz c) y')]
      exact FibOne.mono K O l _ M0 _ _ _ _ (fun z => O.mul_nonneg _ _ (u0 c y) (W0 c z)) (fun z => O.mul_nonneg _ _ (u0 c y') (W0 c z)) (lw c hc y hy) (lw c hc y' hy'))
    (fun c hc y hy => by
      have p := FibOne.mono K O l _ M0 _ _ _ _ (Pc a y) (Pc a y) (uw c hc y hy) (uw c hc y hy)
      rw [FibOne.val K l (Md K w l V m) _ (K.mul (K.mul ρ ρ) (CrossGo.u K B χ (zz c) y)) (K.mul (K.mul ρ ρ) (CrossGo.u K B χ (zz c) y))] at p
      rw [et y y]
      refine O.le_trans _ _ _ (split K O w l V U U0 UV w0 V0 sV a m y) (of_cert K O _ _ _ (to_sub K O _ _ p) ?_)
      unfold FibCel.pk
      generalize mk3 K l (Md K w l V m) (CrossGo.W K B χ (o c) (K.mul (κ c) r)) (CrossGo.W K B χ (o c) (K.mul (κ c) r)) = x1
      generalize mk3 K l (Md K w l V m) (pow K w U l a y) (pow K w U l a y) = x2
      generalize Dy K w l V U a m y = x3
      generalize CrossGo.u K B χ (zz c) y = x4
      lib_ring)
    (by
      rw [← CelMom.sm_li K (fun y => K.mul (w y) (K.add (Dy K w l V U a m y) (Dy K w l V U a m y))) C, hC]
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) hb
      rw [← eB, ← sm_ad]
      refine sm_cg K _ _ (fun y => ?_) l
      generalize Dy K w l V U a m y = x1
      generalize w y = x2
      lib_ring)
    (by
      rw [eh, hC]
      exact O.mul_nonneg _ _ h0 T0)
  rw [eh, hC] at z
  exact z
end

end CutPair
#print axioms CutPair.ed_nn
#print axioms CutPair.u_le
#print axioms CutPair.le_E
#print axioms CutPair.count
#print axioms CutPair.tp_le
#print axioms CutPair.dy_sum
#print axioms CutPair.split
#print axioms CutPair.ab1
#print axioms CutPair.ab2
#print axioms CutPair.lossP
