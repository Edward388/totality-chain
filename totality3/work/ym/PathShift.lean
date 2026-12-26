/-
  ym/PathShift — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 13): moving a path to both sides, step by step, for the
  powers of a kernel; the first step towards CellLoss.PowOv.
  a_t and b_t are maps of the points which keep the weighted sum (for a group: z ↦ z g_t and z ↦ z g_t⁻¹).
    rt_f      x² ≤ y², y ≥ 0 give x ≤ y in an ordered field with a decision of a = 0
    cs_ab     C g² ≤ a b termwise gives C (Σ g)² ≤ (Σ a)(Σ b), without square roots
    shift     **if c_t V(x,y)² ≤ V(a_t x, a_{t+1} y) V(b_t x, b_{t+1} y) for every step, then
              (∏ c_t) Vᵀ(x,y)² ≤ Vᵀ(a_0 x, a_T y) Vᵀ(b_0 x, b_T y)**
    shift0    with a_T = b_T = id: the diagonal value is bounded by two values off the diagonal
  For a Gaussian step the cost −log c_t is the kinetic energy of the displacement g_t − g_{t+1}, so moving one end by h in T equal steps
  costs of order |h|²/T.  That the step condition holds for the kernel of the flat directions (it contains the second difference of the
  potential) is not proved here, and shift0 bounds a product of two values, not one of them, so PowOv stays open.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.CellLoss
import ym.OField

namespace PathShift

open YMChain QBinom UVRec GaussSum CellLoss

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- squares determine nonnegative numbers -/
def Rt : Prop := ∀ x y, O.le K.zero y → O.le (K.mul x x) (K.mul y y) → O.le x y

theorem rt_f (F : OField.OF K O) (dec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) : Rt K O := fun x y hy h => by
  cases O.le_total x y with
  | inl a => exact a
  | inr a =>
    have d := to_sub K O _ _ a
    cases dec (K.add x y) with
    | inl e =>
      -- x = −y ≤ 0 ≤ y
      refine of_cert K O _ _ _ (nn_add K O _ _ hy hy) ?_
      have q : K.add y (K.neg x) = K.add (K.add y y) (K.neg (K.add x y)) := by lib_ring
      rw [q, e]
      lib_ring
    | inr e =>
      have s : O.le K.zero (K.add x y) := by
        have q := nn_add K O _ _ d (nn_add K O _ _ hy hy)
        have i : K.add (K.add x (K.neg y)) (K.add y y) = K.add x y := by lib_ring
        rw [i] at q
        exact q
      have p := O.mul_nonneg _ _ (to_sub K O _ _ h) (F.inv_pos _ s e)
      refine of_cert K O _ _ _ p ?_
      have i : K.mul (K.add (K.mul y y) (K.neg (K.mul x x))) (F.inv (K.add x y)) = K.mul (K.add y (K.neg x)) (K.mul (K.add x y) (F.inv (K.add x y))) := by
        generalize F.inv (K.add x y) = v
        lib_ring
      rw [i, F.mul_inv _ e, K.mul_comm, K.one_mul]

/-- **Cauchy–Schwarz for three lists of terms** -/
theorem cs_ab (rt : Rt K O) {A : Type} (C : R) (c0 : O.le K.zero C) (g a b : A → R) (g0 : ∀ z, O.le K.zero (g z)) (a0 : ∀ z, O.le K.zero (a z)) (b0 : ∀ z, O.le K.zero (b z))
    (h : ∀ z, O.le (K.mul C (K.mul (g z) (g z))) (K.mul (a z) (b z))) : ∀ l : List A, O.le (K.mul C (K.mul (sm K g l) (sm K g l))) (K.mul (sm K a l) (sm K b l))
  | [] => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.mul K.zero K.zero) (K.neg (K.mul C (K.mul K.zero K.zero))) = K.zero
    lib_ring)
  | z :: l => by
    have i := cs_ab rt C c0 g a b g0 a0 b0 h l
    have G := sm_nn K O g l (fun z _ => g0 z)
    have X := sm_nn K O a l (fun z _ => a0 z)
    have Y := sm_nn K O b l (fun z _ => b0 z)
    show O.le (K.mul C (K.mul (K.add (g z) (sm K g l)) (K.add (g z) (sm K g l)))) (K.mul (K.add (a z) (sm K a l)) (K.add (b z) (sm K b l)))
    have hz := h z
    have x0 := a0 z
    have y0 := b0 z
    have u0 := g0 z
    generalize sm K g l = S at i G ⊢
    generalize sm K a l = P at i X ⊢
    generalize sm K b l = Q at i Y ⊢
    generalize g z = u at hz u0 ⊢
    generalize a z = x at hz x0 ⊢
    generalize b z = y at hz y0 ⊢
    -- the cross term: (2 C u S)² ≤ 4 x y P Q ≤ (x Q + y P)²
    have cr : O.le (K.mul C (K.add (K.mul u S) (K.mul u S))) (K.add (K.mul x Q) (K.mul y P)) := by
      refine rt _ _ (nn_add K O _ _ (O.mul_nonneg _ _ x0 Y) (O.mul_nonneg _ _ y0 X)) ?_
      have A1 := O.mul_nonneg _ _ (to_sub K O _ _ hz) (O.mul_nonneg _ _ X Y)
      have A2 := O.mul_nonneg _ _ (to_sub K O _ _ i) (O.mul_nonneg _ _ c0 (TwistGap.sq0 K O u))
      have A3 := nn_add K O _ _ A1 A2
      have A4 := nn_add K O _ _ A3 A3
      refine of_cert K O _ _ _ (nn_add K O _ _ (TwistGap.sq0 K O (K.add (K.mul x Q) (K.neg (K.mul y P)))) (nn_add K O _ _ A4 A4)) ?_
      lib_ring
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ hz) (to_sub K O _ _ i)) (to_sub K O _ _ cr)) ?_
    lib_ring

section
variable {A : Type} (w : A → R) (V : A → A → R) (l : List A)

theorem pow_nn (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) : ∀ n x y, O.le K.zero (pow K w V l n x y)
  | 0, x, y => V0 x y
  | n + 1, x, y => sm_nn K O _ l (fun z _ => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 x z) (pow_nn w0 V0 n z y)))

/-- the product of the costs of the steps t, …, t + n -/
def pc (c : Nat → R) : Nat → Nat → R
  | t, 0 => c t
  | t, n + 1 => K.mul (c t) (pc c (t + 1) n)

theorem pc_nn (c : Nat → R) (c0 : ∀ t, O.le K.zero (c t)) : ∀ n t, O.le K.zero (pc K c t n)
  | 0, t => c0 t
  | n + 1, t => O.mul_nonneg _ _ (c0 t) (pc_nn c c0 n (t + 1))

/-- **moving a path to both sides** -/
theorem shift (rt : Rt K O) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (a b : Nat → A → A) (c : Nat → R) (c0 : ∀ t, O.le K.zero (c t))
    (ia : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (a t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (ib : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (b t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (h : ∀ t x y, O.le (K.mul (c t) (K.mul (V x y) (V x y))) (K.mul (V (a t x) (a (t + 1) y)) (V (b t x) (b (t + 1) y)))) : ∀ n t x y,
    O.le (K.mul (pc K c t n) (K.mul (pow K w V l n x y) (pow K w V l n x y)))
      (K.mul (pow K w V l n (a t x) (a (t + n + 1) y)) (pow K w V l n (b t x) (b (t + n + 1) y)))
  | 0, t, x, y => h t x y
  | n + 1, t, x, y => by
    have j : t + (n + 1) + 1 = t + 1 + n + 1 := by lib_nat
    rw [j]
    have ea : pow K w V l (n + 1) (a t x) (a (t + 1 + n + 1) y) =
        sm K (fun z => K.mul (w z) (K.mul (V (a t x) (a (t + 1) z)) (pow K w V l n (a (t + 1) z) (a (t + 1 + n + 1) y)))) l :=
      (ia (t + 1) (fun z => K.mul (V (a t x) z) (pow K w V l n z (a (t + 1 + n + 1) y)))).symm
    have eb : pow K w V l (n + 1) (b t x) (b (t + 1 + n + 1) y) =
        sm K (fun z => K.mul (w z) (K.mul (V (b t x) (b (t + 1) z)) (pow K w V l n (b (t + 1) z) (b (t + 1 + n + 1) y)))) l :=
      (ib (t + 1) (fun z => K.mul (V (b t x) z) (pow K w V l n z (b (t + 1 + n + 1) y)))).symm
    rw [ea, eb]
    have P := pow_nn K O w V l w0 V0 n
    refine cs_ab K O rt (K.mul (c t) (pc K c (t + 1) n)) (O.mul_nonneg _ _ (c0 t) (pc_nn K O c c0 n (t + 1)))
      (fun z => K.mul (w z) (K.mul (V x z) (pow K w V l n z y))) _ _
      (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 _ _) (P _ _))) (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 _ _) (P _ _)))
      (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 _ _) (P _ _))) (fun z => ?_) l
    have s := h t x z
    have i := shift rt w0 V0 a b c c0 ia ib h n (t + 1) z y
    have p1 := O.mul_nonneg _ _ (V0 (a t x) (a (t + 1) z)) (V0 (b t x) (b (t + 1) z))
    have p2 := O.mul_nonneg _ _ (pc_nn K O c c0 n (t + 1)) (TwistGap.sq0 K O (pow K w V l n z y))
    generalize pow K w V l n z y = m at i p2 ⊢
    generalize pow K w V l n (a (t + 1) z) (a (t + 1 + n + 1) y) = ma at i ⊢
    generalize pow K w V l n (b (t + 1) z) (b (t + 1 + n + 1) y) = mb at i ⊢
    generalize V (a t x) (a (t + 1) z) = va at s p1 ⊢
    generalize V (b t x) (b (t + 1) z) = vb at s p1 ⊢
    generalize pc K c (t + 1) n = cc at i p2 ⊢
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (w z)) (nn_add K O _ _ (O.mul_nonneg _ _ p1 (to_sub K O _ _ i)) (O.mul_nonneg _ _ (to_sub K O _ _ s) p2))) ?_
    generalize V x z = v
    generalize w z = u
    generalize c t = q
    lib_ring

/-- **one end fixed** -/
theorem shift0 (rt : Rt K O) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (a b : Nat → A → A) (c : Nat → R) (c0 : ∀ t, O.le K.zero (c t))
    (ia : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (a t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (ib : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (b t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (h : ∀ t x y, O.le (K.mul (c t) (K.mul (V x y) (V x y))) (K.mul (V (a t x) (a (t + 1) y)) (V (b t x) (b (t + 1) y)))) (n : Nat)
    (ea : ∀ y, a (0 + n + 1) y = y) (eb : ∀ y, b (0 + n + 1) y = y) (x : A) :
    O.le (K.mul (pc K c 0 n) (K.mul (pow K w V l n x x) (pow K w V l n x x))) (K.mul (pow K w V l n (a 0 x) x) (pow K w V l n (b 0 x) x)) := by
  have s := shift K O w V l rt w0 V0 a b c c0 ia ib h n 0 x x
  rw [ea, eb] at s
  exact s

end

end PathShift

#print axioms PathShift.rt_f
#print axioms PathShift.cs_ab
#print axioms PathShift.shift
#print axioms PathShift.shift0
