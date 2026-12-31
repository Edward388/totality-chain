/-
  ym/OneWay — T45, CL1-b3 (Band0, region of BandP, step 47m-12g): the loss of the box from one exchange inequality.
  V a kernel ≥ 0 (not symmetric in general), U any kernel with 0 ≤ U ≤ V (V with some steps cut), C a list of cells.
    Ow       U^a(y,z) U^a(y',u) ≤ ρ V^a(y',z) V^a(y,u) for y, y' in one cell and all z, u: **the first points of two cut paths are exchanged**
    pair     G(y) = Σ_z U^a(y,z) V^m(z,y) satisfies G(y) G(y') ≤ ρ V^n(y',y) V^n(y,y'), n = a + m + 1
    lossO    **(Σ V^n(y,y))² ≤ 4 ρ N Σ V^(2 n + 1)(y,y)**, N the number of cells, if the cut closed paths carry at most one half of the trace
  In ym/CrossTwo a middle kernel B was used which had to be cut and invariant under shifts at the same time; a finite sum is invariant on polynomials only, and a cut
  kernel is no polynomial.  Here the larger kernel is V itself, a polynomial, and there are no reference points o, z₀.
  Ow is OPEN for the box: ym/ExchNum gives it along a classical path for near points.  Lean 4 core only, no axioms.
-/
import ym.CutPair
import ym.EndSwap

namespace OneWay

open YMChain UVRec GaussSum CellLoss GroupMv PairCube CubeMono PolyInv
open HaarSum KerSum LibRat
open SU2Char (cN)
open BoxModes (li)
open CutPair (Ed Tp)

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type} (w : A → R) (l : List A) (V U : A → A → R)

/-- **the exchange of the first points in the cells (open for the box)** -/
def Ow (C : List (List A)) (Ua Va : A → A → R) (ρ : R) : Prop :=
  ∀ c, c ∈ C → ∀ y, y ∈ c → ∀ y', y' ∈ c → ∀ z u, O.le (K.mul (Ua y z) (Ua y' u)) (K.mul ρ (K.mul (Va y' z) (Va y u)))

/-- the closed paths through y with the first steps cut -/
def Gd (a m : Nat) (y : A) : R := I K w l (fun z => K.mul (pow K w U l a y z) (pow K w V l m z y))

/-- **two closed paths against two open ones** -/
theorem pair (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (a m : Nat) (ρ : R) (y y' : A)
    (h : ∀ z u, O.le (K.mul (pow K w U l a y z) (pow K w U l a y' u)) (K.mul ρ (K.mul (pow K w V l a y' z) (pow K w V l a y u)))) :
    O.le (K.mul (Gd K w l V U a m y) (Gd K w l V U a m y')) (K.mul ρ (K.mul (pow K w V l (a + m + 1) y' y) (pow K w V l (a + m + 1) y y'))) := by
  have Pn := PathShift.pow_nn K O w V l w0 V0
  have e1 : K.mul (Gd K w l V U a m y) (Gd K w l V U a m y') =
      I K w l (fun z => I K w l (fun u => K.mul (K.mul (K.mul (pow K w U l a y z) (pow K w V l m z y)) (K.mul (pow K w U l a y' u) (pow K w V l m u y'))) K.one)) := by
    rw [← EndSwap.two_I]
    unfold Gd
    generalize I K w l (fun z => K.mul (pow K w U l a y z) (pow K w V l m z y)) = x1
    generalize I K w l (fun z => K.mul (pow K w U l a y' z) (pow K w V l m z y')) = x2
    lib_ring
  have e2 : K.mul ρ (K.mul (pow K w V l (a + m + 1) y' y) (pow K w V l (a + m + 1) y y')) =
      I K w l (fun z => I K w l (fun u => K.mul (K.mul (K.mul (pow K w V l a y' z) (pow K w V l m z y)) (K.mul (pow K w V l a y u) (pow K w V l m u y'))) ρ)) := by
    rw [← EndSwap.two_I]
    have p := PowSym.sg K w l V m a y' y
    have q := PowSym.sg K w l V m a y y'
    rw [← p, ← q]
    generalize pow K w V l (a + m + 1) y' y = x2
    generalize pow K w V l (a + m + 1) y y' = x1
    lib_ring
  rw [e1, e2]
  refine I_mo K O w l w0 _ _ (fun z => I_mo K O w l w0 _ _ (fun u => ?_))
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (Pn m z y) (Pn m u y')) (to_sub K O _ _ (h z u))) ?_
  generalize pow K w U l a y z = x1
  generalize pow K w U l a y' u = x2
  generalize pow K w V l a y' z = x3
  generalize pow K w V l a y u = x4
  generalize pow K w V l m z y = x5
  generalize pow K w V l m u y' = x6
  lib_ring

/-- the double sum over a list -/
def Db (F : A → A → R) (c : List A) : R := sm K (fun y => sm K (fun y' => K.mul (K.mul (w y) (w y')) (F y y')) c) c

theorem db_app (w0 : ∀ z, O.le K.zero (w z)) (F : A → A → R) (F0 : ∀ x y, O.le K.zero (F x y)) (c c' : List A) : O.le (K.add (Db K w F c) (Db K w F c')) (Db K w F (c ++ c')) := by
  have e : Db K w F (c ++ c') = K.add (K.add (Db K w F c) (sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (F x y)) c') c))
      (K.add (sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (F x y)) c) c') (Db K w F c')) := by
    unfold Db
    rw [sm_cg K _ _ (fun x => sm_app K (fun y => K.mul (K.mul (w x) (w y)) (F x y)) c' c) (c ++ c'), sm_app, sm_ad, sm_ad]
  have p : ∀ a b : List A, O.le K.zero (sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (F x y)) b) a) :=
    fun a b => sm_nn K O _ a (fun x _ => sm_nn K O _ b (fun y _ => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 x) (w0 y)) (F0 x y)))
  rw [e]
  refine of_cert K O _ _ _ (nn_add K O _ _ (p c c') (p c' c)) ?_
  generalize sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (F x y)) c') c = a
  generalize sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (F x y)) c) c' = b
  lib_ring

/-- the cells are a part of all pairs -/
theorem db_cells (w0 : ∀ z, O.le K.zero (w z)) (F : A → A → R) (F0 : ∀ x y, O.le K.zero (F x y)) : ∀ C : List (List A), O.le (sm K (Db K w F) C) (Db K w F (li (fun c => c) C))
  | [] => O.le_refl _
  | c :: C => O.le_trans _ _ _ (of_cert K O _ _ _ (to_sub K O _ _ (db_cells w0 F F0 C)) (by
      show K.add (K.add (Db K w F c) (Db K w F (li (fun c => c) C))) (K.neg (K.add (Db K w F c) (sm K (Db K w F) C))) = _
      lib_ring)) (db_app K O w w0 F F0 c (li (fun c => c) C))

/-- the sum over one cell -/
theorem one (w0 : ∀ z, O.le K.zero (w z)) (G : A → R) (F : A → A → R) (ρ : R) (c : List A) (h : ∀ y, y ∈ c → ∀ y', y' ∈ c → O.le (K.mul (G y) (G y')) (K.mul ρ (F y y'))) :
    O.le (K.mul (tr K w (fun y _ => G y) c) (tr K w (fun y _ => G y) c)) (K.mul ρ (Db K w F c)) := by
  rw [tr_sq]
  unfold Db
  rw [← sm_sc]
  refine sm_mo K O _ _ c (fun y hy => ?_)
  try dsimp only
  rw [← sm_sc]
  refine sm_mo K O _ _ c (fun y' hy' => ?_)
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 y) (w0 y')) (to_sub K O _ _ (h y hy y' hy'))) ?_
  try dsimp only
  generalize G y = x1
  generalize G y' = x2
  generalize F y y' = x3
  generalize w y = x4
  generalize w y' = x5
  lib_ring

/-- the double sum of a power against itself is a trace -/
theorem db_tr (n : Nat) : Db K w (fun y y' => K.mul (pow K w V l n y' y) (pow K w V l n y y')) l = I K w l (fun p => pow K w V l (n + n + 1) p p) := by
  refine Eq.trans ?_ (I_cg K w l _ _ (fun p => (PowSym.sg K w l V n n p p).symm))
  refine sm_cg K _ _ (fun x => ?_) l
  refine Eq.trans ?_ (sm_sc K (w x) (fun y => K.mul (w y) (K.mul (pow K w V l n x y) (pow K w V l n y x))) l)
  refine sm_cg K _ _ (fun y => ?_) l
  show K.mul (K.mul (w x) (w y)) (K.mul (pow K w V l n y x) (pow K w V l n x y)) = K.mul (w x) (K.mul (w y) (K.mul (pow K w V l n x y) (pow K w V l n y x)))
  generalize pow K w V l n x y = r1
  generalize pow K w V l n y x = r2
  generalize w x = r3
  generalize w y = r4
  lib_ring

/-- **the trace against the cut closed paths** -/
theorem parts (U0 : ∀ x y, O.le K.zero (U x y)) (UV : ∀ x y, O.le (U x y) (V x y)) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (a m : Nat) :
    O.le (tr K w (pow K w V l (a + m + 1)) l) (K.add (tr K w (fun y _ => Gd K w l V U a m y) l) (K.mul (cN K (a + 1)) (Tp K w l V U (a + m)))) := by
  have Pn := PathShift.pow_nn K O w V l w0 V0
  rw [← CutPair.count K w l V U a m]
  show O.le (I K w l (fun y => pow K w V l (a + m + 1) y y)) (K.add (I K w l (fun y => Gd K w l V U a m y)) _)
  rw [← I_ad]
  refine I_mo K O w l w0 _ _ (fun y => ?_)
  try dsimp only
  rw [show (a + m + 1 : Nat) = a + m + 1 from rfl, sg' y]
  unfold Gd
  rw [← I_ad]
  refine I_mo K O w l w0 _ _ (fun z => ?_)
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (CutPair.le_E K O w l V U U0 UV w0 V0 a y z)) (Pn m z y)) ?_
  try dsimp only
  generalize pow K w V l a y z = x1
  generalize pow K w U l a y z = x2
  generalize Ed K w l V U a y z = x3
  generalize pow K w V l m z y = x4
  lib_ring
where
  sg' (y : A) : pow K w V l (a + m + 1) y y = I K w l (fun z => K.mul (pow K w V l a y z) (pow K w V l m z y)) := by
    rw [show (a + m + 1 : Nat) = a + m + 1 from rfl]
    exact PowSym.sg K w l V m a y y

/-- **the loss from one exchange inequality** -/
theorem lossO (h1 : O.le K.zero K.one) (U0 : ∀ x y, O.le K.zero (U x y)) (UV : ∀ x y, O.le (U x y) (V x y)) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y))
    (a m : Nat) (C : List (List A)) (hC : li (fun c => c) C = l) (ρ : R) (ρ0 : O.le K.zero ρ) (H : Ow K O C (pow K w U l a) (pow K w V l a) ρ)
    (hb : O.le (K.add (K.mul (cN K (a + 1)) (Tp K w l V U (a + m))) (K.mul (cN K (a + 1)) (Tp K w l V U (a + m)))) (I K w l (fun p => pow K w V l (a + m + 1) p p))) :
    O.le (K.mul (I K w l (fun p => pow K w V l (a + m + 1) p p)) (I K w l (fun p => pow K w V l (a + m + 1) p p)))
      (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) ρ) (cN K C.length))
        (I K w l (fun p => pow K w V l (a + m + 1 + (a + m + 1) + 1) p p))) := by
  have Pn := PathShift.pow_nn K O w V l w0 V0
  have pt := parts K O w l V U U0 UV w0 V0 a m
  have t0 : O.le K.zero (tr K w (pow K w V l (a + m + 1)) l) := sm_nn K O _ _ (fun p _ => O.mul_nonneg _ _ (w0 p) (Pn _ p p))
  rw [← db_tr]
  change O.le (K.mul (tr K w (pow K w V l (a + m + 1)) l) (tr K w (pow K w V l (a + m + 1)) l)) _
  change O.le _ (tr K w (pow K w V l (a + m + 1)) l) at hb
  have cl : ∀ c, c ∈ C → O.le (K.mul (tr K w (fun y _ => Gd K w l V U a m y) c) (tr K w (fun y _ => Gd K w l V U a m y) c)) (K.mul ρ (Db K w (fun y y' => K.mul (pow K w V l (a + m + 1) y' y) (pow K w V l (a + m + 1) y y')) c)) := fun c hc =>
    one K O w w0 (Gd K w l V U a m) _ ρ c (fun y hy y' hy' => pair K O w l V U w0 V0 a m ρ y y' (H c hc y hy y' hy'))
  have s1 := sq_cs K O (fun c => tr K w (fun y _ => Gd K w l V U a m y) c) C
  have s2 := sm_mo K O _ (fun c => K.mul ρ (Db K w (fun y y' => K.mul (pow K w V l (a + m + 1) y' y) (pow K w V l (a + m + 1) y y')) c)) C cl
  rw [sm_sc] at s2
  have s3 := db_cells K O w w0 (fun y y' => K.mul (pow K w V l (a + m + 1) y' y) (pow K w V l (a + m + 1) y y')) (fun x y => O.mul_nonneg _ _ (Pn _ y x) (Pn _ x y)) C
  have e : sm K (fun c => tr K w (fun y _ => Gd K w l V U a m y) c) C = tr K w (fun y _ => Gd K w l V U a m y) l := by
    rw [← hC]
    exact (tr_cells K w (fun y _ => Gd K (w) (li (fun c => c) C) V U a m y) C).symm
  rw [e] at s1
  rw [hC] at s3
  have cn := SU2CharExp.cN_nn K O h1 C.length
  try dsimp only at s1 s2
  generalize sm K (fun c => K.mul (tr K w (fun y _ => Gd K w l V U a m y) c) (tr K w (fun y _ => Gd K w l V U a m y) c)) C = q1 at s1 s2
  generalize sm K (fun c => Db K w (fun y y' => K.mul (pow K w V l (a + m + 1) y' y) (pow K w V l (a + m + 1) y y')) c) C = q2 at s2 s3
  generalize Db K w (fun y y' => K.mul (pow K w V l (a + m + 1) y' y) (pow K w V l (a + m + 1) y y')) l = q3 at s3 ⊢
  generalize tr K w (fun y _ => Gd K w l V U a m y) l = g at s1 pt
  generalize tr K w (pow K w V l (a + m + 1)) l = t at t0 hb pt ⊢
  generalize K.mul (cN K (a + 1)) (Tp K w l V U (a + m)) = d at hb pt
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

end OneWay
#print axioms OneWay.pair
#print axioms OneWay.one
#print axioms OneWay.parts
#print axioms OneWay.lossO
#print axioms OneWay.db_app
#print axioms OneWay.db_cells
#print axioms OneWay.db_tr
