/-
  ym/FibProd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 46b-1): the condition on the fibres of ym/FibLoss for
  kernels close to a product.
    fib       for F ⊗ k: β F(x,x) F(x',x') ≤ θ F(x,x')² and (tr k)² ≤ c Σ k² give the condition with the constant θ c
    two       **the losses of independent directions multiply**: (tr k⊗k')² ≤ c c' Σ (k⊗k')²
    near      **if a M₀ ≤ M ≤ b M₀ pointwise (0 ≤ a, b), the condition for M₀ with c gives a² β dg dg ≤ b² c ov for M**
  In near the numbers a, b compare the full kernels; for the slice they are not known to be uniform in the box.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.FibLoss

namespace FibProd

open YMChain QBinom UVRec GaussSum CellLoss CubeMono PushProd FibLoss

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A B : Type}

/-- the trace and the sum of the squares -/
def tr1 (w : B → R) (l : List B) (k : B → B → R) : R := I K w l (fun y => k y y)
def hs1 (w : B → R) (l : List B) (k : B → B → R) : R := I K w l (fun y => I K w l (fun y' => K.mul (k y y') (k y y')))

/-- the product of two kernels -/
def ot (F : A → A → R) (k : B → B → R) (p q : A × B) : R := K.mul (F p.1 q.1) (k p.2 q.2)

theorem mm (x y z u : R) (x0 : O.le K.zero x) (z0 : O.le K.zero z) (h : O.le x y) (h' : O.le z u) : O.le (K.mul x z) (K.mul y u) :=
  of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (O.le_trans _ _ _ x0 h) (to_sub K O _ _ h')) (O.mul_nonneg _ _ z0 (to_sub K O _ _ h))) (by lib_ring)

section
variable (w : A → R) (l : List A) (w' : B → R) (l' : List B) (F : A → A → R) (k : B → B → R)

theorem dg_e (x : A) : dg K w' l' (ot K F k) x = K.mul (F x x) (tr1 K w' l' k) := I_c K w' l' (F x x) (fun y => k y y)

theorem ov_e (x x' : A) : ov K w' l' (ot K F k) x x' = K.mul (K.mul (F x x') (F x x')) (hs1 K w' l' k) := by
  refine Eq.trans (I_cg K w' l' _ (fun y => K.mul (K.mul (F x x') (F x x')) (I K w' l' (fun y' => K.mul (k y y') (k y y')))) (fun y => ?_)) (I_c K w' l' _ _)
  refine Eq.trans (I_cg K w' l' _ (fun y' => K.mul (K.mul (F x x') (F x x')) (K.mul (k y y') (k y y'))) (fun y' => ?_)) (I_c K w' l' _ _)
  show K.mul (K.mul (F x x') (k y y')) (K.mul (F x x') (k y y')) = _
  generalize F x x' = a
  generalize k y y' = b
  lib_ring

/-- **the condition on the fibres for a product** -/
theorem fib (β : A → A → R) (θ c : R) (θ0 : O.le K.zero θ) (sq : ∀ x : R, O.le K.zero (K.mul x x))
    (hF : ∀ x x', O.le (K.mul (β x x') (K.mul (F x x) (F x' x'))) (K.mul θ (K.mul (F x x') (F x x'))))
    (hk : O.le (K.mul (tr1 K w' l' k) (tr1 K w' l' k)) (K.mul c (hs1 K w' l' k))) : Fib K O w' l' (ot K F k) β (K.mul θ c) := fun x x' => by
  rw [dg_e, dg_e, ov_e]
  have p := O.mul_nonneg _ _ (sq (tr1 K w' l' k)) (to_sub K O _ _ (hF x x'))
  have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ θ0 (sq (F x x'))) (to_sub K O _ _ hk)
  refine of_cert K O _ _ _ (nn_add K O _ _ p q) ?_
  generalize tr1 K w' l' k = t
  generalize hs1 K w' l' k = h
  generalize F x x' = f
  generalize F x x = f1
  generalize F x' x' = f2
  generalize β x x' = b
  lib_ring

theorem tr_ot : tr1 K (ww K w w') (px l' l) (ot K F k) = K.mul (tr1 K w l F) (tr1 K w' l' k) := by
  refine (tr_e K w l w' l' (ot K F k)).trans (Eq.trans (I_cg K w l _ (fun x => K.mul (tr1 K w' l' k) (F x x)) (fun x => ?_)) ((I_c K w l _ _).trans (K.mul_comm _ _)))
  rw [dg_e, K.mul_comm]

theorem hs_ot : hs1 K (ww K w w') (px l' l) (ot K F k) = K.mul (hs1 K w l F) (hs1 K w' l' k) := by
  refine (hs_e K w l w' l' (ot K F k)).trans ?_
  refine Eq.trans (I_cg K w l _ (fun x => K.mul (hs1 K w' l' k) (I K w l (fun x' => K.mul (F x x') (F x x')))) (fun x => ?_)) ((I_c K w l _ _).trans (K.mul_comm _ _))
  refine Eq.trans (I_cg K w l _ (fun x' => K.mul (hs1 K w' l' k) (K.mul (F x x') (F x x'))) (fun x' => ?_)) (I_c K w l _ _)
  rw [ov_e, K.mul_comm]

/-- **independent directions** -/
theorem two (c c' : R) (sq : ∀ x : R, O.le K.zero (K.mul x x)) (h0 : O.le K.zero (K.mul c (hs1 K w l F))) (h : O.le (K.mul (tr1 K w l F) (tr1 K w l F)) (K.mul c (hs1 K w l F)))
    (h' : O.le (K.mul (tr1 K w' l' k) (tr1 K w' l' k)) (K.mul c' (hs1 K w' l' k))) :
    O.le (K.mul (tr1 K (ww K w w') (px l' l) (ot K F k)) (tr1 K (ww K w w') (px l' l) (ot K F k))) (K.mul (K.mul c c') (hs1 K (ww K w w') (px l' l) (ot K F k))) := by
  rw [tr_ot, hs_ot]
  have p := O.mul_nonneg _ _ (sq (tr1 K w' l' k)) (to_sub K O _ _ h)
  have q := O.mul_nonneg _ _ h0 (to_sub K O _ _ h')
  refine of_cert K O _ _ _ (nn_add K O _ _ p q) ?_
  generalize tr1 K w l F = t
  generalize hs1 K w l F = s
  generalize tr1 K w' l' k = t'
  generalize hs1 K w' l' k = s'
  lib_ring
end

section
variable (w' : B → R) (l' : List B) (w0 : ∀ y, O.le K.zero (w' y)) (M M0 : A × B → A × B → R) (β : A → A → R) (a b c : R)
  (a0 : O.le K.zero a) (b0 : O.le K.zero b) (c0 : O.le K.zero c) (β0 : ∀ x x', O.le K.zero (β x x')) (m0 : ∀ p q, O.le K.zero (M0 p q))
  (lo : ∀ p q, O.le (K.mul a (M0 p q)) (M p q)) (up : ∀ p q, O.le (M p q) (K.mul b (M0 p q)))

include w0 a0 m0 lo in
theorem dg_nn (x : A) : O.le K.zero (dg K w' l' M x) := I_nn K O w' l' w0 _ (fun y => O.le_trans _ _ _ (O.mul_nonneg _ _ a0 (m0 _ _)) (lo _ _))

include w0 up in
theorem dg_le (x : A) : O.le (dg K w' l' M x) (K.mul b (dg K w' l' M0 x)) := by
  unfold dg
  rw [← I_c K w' l' b]
  exact I_mo K O w' l' w0 _ _ (fun y => up _ _)

include w0 a0 m0 lo in
theorem ov_ge (x x' : A) : O.le (K.mul (K.mul a a) (ov K w' l' M0 x x')) (ov K w' l' M x x') := by
  unfold ov
  rw [← I_c K w' l' (K.mul a a)]
  refine I_mo K O w' l' w0 _ _ (fun y => ?_)
  rw [← I_c K w' l' (K.mul a a)]
  refine I_mo K O w' l' w0 _ _ (fun y' => ?_)
  have p := O.mul_nonneg _ _ a0 (m0 (x, y) (x', y'))
  have q := mm K O _ _ _ _ p p (lo (x, y) (x', y')) (lo (x, y) (x', y'))
  refine of_cert K O _ _ _ (to_sub K O _ _ q) ?_
  generalize M0 (x, y) (x', y') = u
  generalize M (x, y) (x', y') = v
  lib_ring

include w0 a0 b0 c0 β0 m0 lo up in
/-- **the condition for a kernel close to another one** -/
theorem near (F : Fib K O w' l' M0 β c) : Fib K O w' l' M (fun x x' => K.mul (K.mul a a) (β x x')) (K.mul (K.mul b b) c) := fun x x' => by
  have d := mm K O _ _ _ _ (dg_nn K O w' l' w0 M M0 a a0 m0 lo x) (dg_nn K O w' l' w0 M M0 a a0 m0 lo x') (dg_le K O w' l' w0 M M0 b up x) (dg_le K O w' l' w0 M M0 b up x')
  have aa := O.mul_nonneg _ _ a0 a0
  have bb := O.mul_nonneg _ _ b0 b0
  have p1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ aa (β0 x x')) (to_sub K O _ _ d)
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ aa bb) (to_sub K O _ _ (F x x'))
  have p3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ bb c0) (to_sub K O _ _ (ov_ge K O w' l' w0 M M0 a a0 m0 lo x x'))
  show O.le (K.mul (K.mul (K.mul a a) (β x x')) (K.mul (dg K w' l' M x) (dg K w' l' M x'))) (K.mul (K.mul (K.mul b b) c) (ov K w' l' M x x'))
  refine of_cert K O _ _ _ (nn_add K O _ _ p1 (nn_add K O _ _ p2 p3)) ?_
  generalize dg K w' l' M x = d1
  generalize dg K w' l' M x' = d2
  generalize dg K w' l' M0 x = e1
  generalize dg K w' l' M0 x' = e2
  generalize ov K w' l' M x x' = o1
  generalize ov K w' l' M0 x x' = o2
  generalize β x x' = z
  lib_ring
end

end FibProd

#print axioms FibProd.fib
#print axioms FibProd.two
#print axioms FibProd.near
