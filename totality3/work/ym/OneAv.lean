/-
  ym/OneAv — T45, CL1-b3 (Band0, region of BandP, step 47m-12l): the loss from one exchange inequality, with the constant rotations averaged.
  V is the kernel of a step with the root fixed, W the kernel averaged over the constant rotations at the root (ym/RootEnd), U a cut of V.
  Only two properties of W are used: V after a power of W, and a power of W after V, is the next power of W.
    lft      V^a W^m = W^(a+m+1)
    cnt      the closed paths with a cut step among the first a + 1: (a + 1) Σ Σ (V - U)(y,z) W^(a+m)(z,y)
    pairA    G(y) = Σ_z U^a(y,z) W^m(z,y) satisfies G(y) G(y') ≤ ρ W^n(y',y) W^n(y,y')
    lossA    **(Σ W^n(y,y))² ≤ 4 ρ N Σ W^(2 n + 1)(y,y)**, n = a + m + 1, from OneWay.Ow for U and V, if the cut closed paths carry at most one half of the trace
  The exchange inequality is asked for the kernel with the root fixed only, where the form of a step has no zero direction.  Lean 4 core only, no axioms.
-/
import ym.OneWay
import ym.RootEnd

namespace OneAv

open YMChain UVRec GaussSum CellLoss GroupMv PairCube CubeMono PolyInv
open HaarSum KerSum LibRat
open SU2Char (cN)
open BoxModes (li)
open CutPair (Ed)
open OneWay (Ow Db)

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type} (w : A → R) (l : List A) (V U W : A → A → R)
variable (hl : ∀ r x y, I K w l (fun z => K.mul (V x z) (pow K w W l r z y)) = pow K w W l (r + 1) x y)
  (hr : ∀ r x y, I K w l (fun z => K.mul (pow K w W l r x z) (V z y)) = pow K w W l (r + 1) x y)

include hl in
/-- **the powers of V in front of the powers of W** -/
theorem lft : ∀ a m x y, I K w l (fun z => K.mul (pow K w V l a x z) (pow K w W l m z y)) = pow K w W l (a + m + 1) x y
  | 0, m, x, y => by
    rw [Nat.zero_add]
    exact hl m x y
  | a + 1, m, x, y => by
    rw [show a + 1 + m + 1 = (a + m + 1) + 1 by lib_nat, ← hl (a + m + 1) x y]
    have e1 : ∀ z, K.mul (pow K w V l (a + 1) x z) (pow K w W l m z y) = I K w l (fun u => K.mul (V x u) (K.mul (pow K w V l a u z) (pow K w W l m z y))) := fun z => by
      rw [PowSym.pow_s, K.mul_comm, ← I_c]
      refine I_cg K w l _ _ (fun u => ?_)
      generalize pow K w V l a u z = p
      generalize pow K w W l m z y = q
      generalize V x u = r
      lib_ring
    refine (I_cg K w l _ _ e1).trans ((I_sw K w l (fun z u => K.mul (V x u) (K.mul (pow K w V l a u z) (pow K w W l m z y)))).trans ?_)
    refine I_cg K w l _ _ (fun u => ?_)
    rw [I_c, lft a m u y]

/-- the closed paths of W with one cut step -/
def Tq (n : Nat) : R := I K w l (fun y => I K w l (fun z => K.mul (K.add (V y z) (K.neg (U y z))) (pow K w W l n z y)))

include hl hr in
/-- **the closed paths with a cut step among the first k + 1** -/
theorem cnt : ∀ k r, I K w l (fun y => I K w l (fun z => K.mul (Ed K w l V U k y z) (pow K w W l r z y))) = K.mul (cN K (k + 1)) (Tq K w l V U W (k + r))
  | 0, r => by
    rw [show 0 + r = r from Nat.zero_add r]
    show Tq K w l V U W r = K.mul (K.add K.one K.zero) (Tq K w l V U W r)
    lib_ring
  | k + 1, r => by
    have e1 : ∀ y z, K.mul (Ed K w l V U (k + 1) y z) (pow K w W l r z y) =
        I K w l (fun x => K.add (K.mul (K.add (V y x) (K.neg (U y x))) (K.mul (pow K w V l k x z) (pow K w W l r z y))) (K.mul (Ed K w l V U k x z) (K.mul (pow K w W l r z y) (V y x)))) := fun y z => by
      show K.mul (I K w l (fun x => K.add (K.mul (K.add (V y x) (K.neg (U y x))) (pow K w V l k x z)) (K.mul (V y x) (Ed K w l V U k x z)))) _ = _
      rw [K.mul_comm, ← I_c]
      refine I_cg K w l _ _ (fun x => ?_)
      generalize pow K w V l k x z = p
      generalize pow K w W l r z y = q
      generalize V y x = s
      generalize U y x = t
      generalize Ed K w l V U k x z = f
      lib_ring
    have e2 : ∀ y, I K w l (fun z => K.mul (Ed K w l V U (k + 1) y z) (pow K w W l r z y)) =
        K.add (I K w l (fun x => K.mul (K.add (V y x) (K.neg (U y x))) (pow K w W l (k + 1 + r) x y)))
          (I K w l (fun x => I K w l (fun z => K.mul (Ed K w l V U k x z) (K.mul (pow K w W l r z y) (V y x))))) := fun y => by
      refine (I_cg K w l _ _ (e1 y)).trans ((I_sw K w l (fun z x => K.add (K.mul (K.add (V y x) (K.neg (U y x))) (K.mul (pow K w V l k x z) (pow K w W l r z y))) (K.mul (Ed K w l V U k x z) (K.mul (pow K w W l r z y) (V y x))))).trans ?_)
      rw [← I_ad]
      refine I_cg K w l _ _ (fun x => ?_)
      rw [I_ad, I_c, lft K w l V W hl k r x y, show k + r + 1 = k + 1 + r by lib_nat]
    rw [I_cg K w l _ _ e2, I_ad]
    have e3 : I K w l (fun y => I K w l (fun x => I K w l (fun z => K.mul (Ed K w l V U k x z) (K.mul (pow K w W l r z y) (V y x))))) = K.mul (cN K (k + 1)) (Tq K w l V U W (k + 1 + r)) := by
      rw [show k + 1 + r = k + (r + 1) by lib_nat, ← cnt k (r + 1)]
      refine (I_sw K w l (fun y x => I K w l (fun z => K.mul (Ed K w l V U k x z) (K.mul (pow K w W l r z y) (V y x))))).trans (I_cg K w l _ _ (fun x => ?_))
      refine (I_sw K w l (fun y z => K.mul (Ed K w l V U k x z) (K.mul (pow K w W l r z y) (V y x)))).trans (I_cg K w l _ _ (fun z => ?_))
      rw [I_c, hr r z x]
    rw [e3]
    show K.add (Tq K w l V U W (k + 1 + r)) (K.mul (cN K (k + 1)) (Tq K w l V U W (k + 1 + r))) = K.mul (K.add K.one (cN K (k + 1))) (Tq K w l V U W (k + 1 + r))
    generalize Tq K w l V U W (k + 1 + r) = x
    generalize cN K (k + 1) = y
    lib_ring

/-- the closed paths through y with the first steps cut -/
def Ga (a m : Nat) (y : A) : R := I K w l (fun z => K.mul (pow K w U l a y z) (pow K w W l m z y))

include hl in
/-- **two closed paths against two open ones** -/
theorem pairA (w0 : ∀ z, O.le K.zero (w z)) (W0 : ∀ x y, O.le K.zero (W x y)) (a m : Nat) (ρ : R) (y y' : A)
    (h : ∀ z u, O.le (K.mul (pow K w U l a y z) (pow K w U l a y' u)) (K.mul ρ (K.mul (pow K w V l a y' z) (pow K w V l a y u)))) :
    O.le (K.mul (Ga K w l U W a m y) (Ga K w l U W a m y')) (K.mul ρ (K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y'))) := by
  have Pn := PathShift.pow_nn K O w W l w0 W0
  have e1 : K.mul (Ga K w l U W a m y) (Ga K w l U W a m y') =
      I K w l (fun z => I K w l (fun u => K.mul (K.mul (K.mul (pow K w U l a y z) (pow K w W l m z y)) (K.mul (pow K w U l a y' u) (pow K w W l m u y'))) K.one)) := by
    rw [← EndSwap.two_I]
    unfold Ga
    generalize I K w l (fun z => K.mul (pow K w U l a y z) (pow K w W l m z y)) = x1
    generalize I K w l (fun z => K.mul (pow K w U l a y' z) (pow K w W l m z y')) = x2
    lib_ring
  have e2 : K.mul ρ (K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y')) =
      I K w l (fun z => I K w l (fun u => K.mul (K.mul (K.mul (pow K w V l a y' z) (pow K w W l m z y)) (K.mul (pow K w V l a y u) (pow K w W l m u y'))) ρ)) := by
    rw [← EndSwap.two_I, lft K w l V W hl a m y' y, lft K w l V W hl a m y y']
    generalize pow K w W l (a + m + 1) y' y = x2
    generalize pow K w W l (a + m + 1) y y' = x1
    lib_ring
  rw [e1, e2]
  refine I_mo K O w l w0 _ _ (fun z => I_mo K O w l w0 _ _ (fun u => ?_))
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (Pn m z y) (Pn m u y')) (to_sub K O _ _ (h z u))) ?_
  generalize pow K w U l a y z = x1
  generalize pow K w U l a y' u = x2
  generalize pow K w V l a y' z = x3
  generalize pow K w V l a y u = x4
  generalize pow K w W l m z y = x5
  generalize pow K w W l m u y' = x6
  lib_ring

include hl hr in
/-- **the trace against the cut closed paths** -/
theorem partA (U0 : ∀ x y, O.le K.zero (U x y)) (UV : ∀ x y, O.le (U x y) (V x y)) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (W0 : ∀ x y, O.le K.zero (W x y)) (a m : Nat) :
    O.le (tr K w (pow K w W l (a + m + 1)) l) (K.add (tr K w (fun y _ => Ga K w l U W a m y) l) (K.mul (cN K (a + 1)) (Tq K w l V U W (a + m)))) := by
  have Pn := PathShift.pow_nn K O w W l w0 W0
  rw [← cnt K w l V U W hl hr a m]
  show O.le (I K w l (fun y => pow K w W l (a + m + 1) y y)) (K.add (I K w l (fun y => Ga K w l U W a m y)) _)
  rw [← I_ad]
  refine I_mo K O w l w0 _ _ (fun y => ?_)
  rw [← lft K w l V W hl a m y y]
  unfold Ga
  rw [← I_ad]
  refine I_mo K O w l w0 _ _ (fun z => ?_)
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (CutPair.le_E K O w l V U U0 UV w0 V0 a y z)) (Pn m z y)) ?_
  generalize pow K w V l a y z = x1
  generalize pow K w U l a y z = x2
  generalize Ed K w l V U a y z = x3
  generalize pow K w W l m z y = x4
  lib_ring

include hl hr in
/-- **the loss from one exchange inequality, with the rotations averaged** -/
theorem lossA (h1 : O.le K.zero K.one) (U0 : ∀ x y, O.le K.zero (U x y)) (UV : ∀ x y, O.le (U x y) (V x y)) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y))
    (W0 : ∀ x y, O.le K.zero (W x y)) (a m : Nat) (C : List (List A)) (hC : ∀ f : A → R, sm K f (li (fun c => c) C) = sm K f l) (ρ : R) (ρ0 : O.le K.zero ρ) (H : Ow K O C (pow K w U l a) (pow K w V l a) ρ)
    (hb : O.le (K.add (K.mul (cN K (a + 1)) (Tq K w l V U W (a + m))) (K.mul (cN K (a + 1)) (Tq K w l V U W (a + m)))) (I K w l (fun p => pow K w W l (a + m + 1) p p))) :
    O.le (K.mul (I K w l (fun p => pow K w W l (a + m + 1) p p)) (I K w l (fun p => pow K w W l (a + m + 1) p p)))
      (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) ρ) (cN K C.length)) (I K w l (fun p => pow K w W l (a + m + 1 + (a + m + 1) + 1) p p))) := by
  have Pn := PathShift.pow_nn K O w W l w0 W0
  have pt := partA K O w l V U W hl hr U0 UV w0 V0 W0 a m
  have t0 : O.le K.zero (tr K w (pow K w W l (a + m + 1)) l) := sm_nn K O _ _ (fun p _ => O.mul_nonneg _ _ (w0 p) (Pn _ p p))
  rw [← OneWay.db_tr]
  change O.le (K.mul (tr K w (pow K w W l (a + m + 1)) l) (tr K w (pow K w W l (a + m + 1)) l)) _
  change O.le _ (tr K w (pow K w W l (a + m + 1)) l) at hb
  have cl : ∀ c, c ∈ C → O.le (K.mul (tr K w (fun y _ => Ga K w l U W a m y) c) (tr K w (fun y _ => Ga K w l U W a m y) c))
      (K.mul ρ (Db K w (fun y y' => K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y')) c)) := fun c hc =>
    OneWay.one K O w w0 (Ga K w l U W a m) _ ρ c (fun y hy y' hy' => pairA K O w l V U W hl w0 W0 a m ρ y y' (H c hc y hy y' hy'))
  have s1 := sq_cs K O (fun c => tr K w (fun y _ => Ga K w l U W a m y) c) C
  have s2 := sm_mo K O _ (fun c => K.mul ρ (Db K w (fun y y' => K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y')) c)) C cl
  rw [sm_sc] at s2
  have s3 := OneWay.db_cells K O w w0 (fun y y' => K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y')) (fun x y => O.mul_nonneg _ _ (Pn _ y x) (Pn _ x y)) C
  have e : sm K (fun c => tr K w (fun y _ => Ga K w l U W a m y) c) C = tr K w (fun y _ => Ga K w l U W a m y) l :=
    (tr_cells K w (fun y _ => Ga K w l U W a m y) C).symm.trans (hC (fun x => K.mul (w x) (Ga K w l U W a m x)))
  rw [e] at s1
  have eD : Db K w (fun y y' => K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y')) (li (fun c => c) C) = Db K w (fun y y' => K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y')) l :=
    (hC (fun y => sm K (fun y' => K.mul (K.mul (w y) (w y')) (K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y'))) (li (fun c => c) C))).trans
      (sm_cg K _ _ (fun y => hC (fun y' => K.mul (K.mul (w y) (w y')) (K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y')))) l)
  rw [eD] at s3
  have cn := SU2CharExp.cN_nn K O h1 C.length
  try dsimp only at s1 s2
  generalize sm K (fun c => K.mul (tr K w (fun y _ => Ga K w l U W a m y) c) (tr K w (fun y _ => Ga K w l U W a m y) c)) C = q1 at s1 s2
  generalize sm K (fun c => Db K w (fun y y' => K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y')) c) C = q2 at s2 s3
  generalize Db K w (fun y y' => K.mul (pow K w W l (a + m + 1) y' y) (pow K w W l (a + m + 1) y y')) l = q3 at s3 ⊢
  generalize tr K w (fun y _ => Ga K w l U W a m y) l = g at s1 pt
  generalize tr K w (pow K w W l (a + m + 1)) l = t at t0 hb pt ⊢
  generalize K.mul (cN K (a + 1)) (Tq K w l V U W (a + m)) = d at hb pt
  generalize cN K C.length = n at s1 cn ⊢
  have tg : O.le t (K.add g g) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ pt) (to_sub K O _ _ pt)) (to_sub K O _ _ hb)) ?_
    lib_ring
  have tt := TwGroup.mul2 K O _ _ _ _ t0 t0 tg tg
  have b1 := to_sub K O _ _ s1
  have b2 := O.mul_nonneg _ _ cn (nn_add K O _ _ (to_sub K O _ _ s2) (O.mul_nonneg _ _ ρ0 (to_sub K O _ _ s3)))
  have b3 := nn_add K O _ _ b1 b2
  refine O.le_trans _ _ _ tt (of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ b3 b3) (nn_add K O _ _ b3 b3)) ?_)
  lib_ring

end OneAv
#print axioms OneAv.lft
#print axioms OneAv.cnt
#print axioms OneAv.pairA
#print axioms OneAv.partA
#print axioms OneAv.lossA
