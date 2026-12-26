/-
  ym/CubeMono — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 28): the comparison Cube of ym/AvgLoss from a property
  of the weight alone, with no hypothesis on the diagonal d of the power of the kernel.
  a(ω) = Σ_u d(ω u) d(u) is of positive type, so a weight which is spread out by a symmetric kernel r gives a smaller sum:
    sp        the spread weight β_r(ω) = Σ_x Σ_x' χ(ω x) r(x,x') χ(x'), r invariant under the group
    form      Σ_ω β_r(ω) a(ω) = Σ_x Σ_x' r(x,x') S(x) S(x'), S(x) = Σ_y d(y) χ(y x)
    mono      **Σ β_r a ≤ Σ β a** for r ≥ 0 symmetric with row sums at most 1
    Push      **the property which is left**: Σ_ω β(ω) f(ω³) ≤ C Σ_ω β_r(ω) f(ω) for every f ≥ 0
    cube      **Push gives Cube with J' = C**
  For SU(2) and heat kernels of times t and 9 t the ratio of the two densities is 3 sin θ / sin 3θ at angle θ, that is 1 + O(θ²) for
  each link (an estimate, not proved here); so C is near 1 as long as the number of links times t is small.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.AvgLoss

namespace CubeMono

open YMChain QBinom UVRec GaussSum CellLoss PathShift GroupMv PairCube

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable {A : Type} (G : Gp A) (S : As G) (w : A → R) (l : List A)

/-- the weighted sum -/
def I (f : A → R) : R := sm K (fun x => K.mul (w x) (f x)) l

theorem I_cg (f g : A → R) (h : ∀ x, f x = g x) : I K w l f = I K w l g := sm_cg K _ _ (fun x => by rw [h x]) l
theorem I_sw (H : A → A → R) : I K w l (fun y => I K w l (fun z => H y z)) = I K w l (fun z => I K w l (fun y => H y z)) := swp K w l H
theorem I_c (c : R) (f : A → R) : I K w l (fun u => K.mul c (f u)) = K.mul c (I K w l f) := out K w l c f
theorem I_ad (f g : A → R) : I K w l (fun x => K.add (f x) (g x)) = K.add (I K w l f) (I K w l g) := by
  exact (sm_cg K (fun x => K.mul (w x) (K.add (f x) (g x))) (fun x => K.add (K.mul (w x) (f x)) (K.mul (w x) (g x))) (fun x => by lib_ring) l).trans (sm_ad K _ _ l)
theorem I_mo (w0 : ∀ z, O.le K.zero (w z)) (f g : A → R) (h : ∀ x, O.le (f x) (g x)) : O.le (I K w l f) (I K w l g) :=
  sm_mo K O _ _ l (fun x _ => of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 x) (to_sub K O _ _ (h x))) (by lib_ring))
theorem I_nn (w0 : ∀ z, O.le K.zero (w z)) (f : A → R) (h : ∀ x, O.le K.zero (f x)) : O.le K.zero (I K w l f) :=
  sm_nn K O _ l (fun x _ => O.mul_nonneg _ _ (w0 x) (h x))

/-- a product of two sums -/
theorem I_mu (f g : A → R) : K.mul (I K w l f) (I K w l g) = I K w l (fun y => I K w l (fun z => K.mul (f y) (g z))) := by
  rw [I_cg K w l (fun y => I K w l (fun z => K.mul (f y) (g z))) (fun y => K.mul (I K w l g) (f y)) (fun y => by rw [I_c, K.mul_comm]), I_c, K.mul_comm]

variable (χ d : A → R) (r : A → A → R)

/-- the spread weight -/
def sp (g : A) : R := I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (χ (G.mu g x)) (χ x'))))
/-- the sum of d over a translate of the cell -/
def tl (x : A) : R := I K w l (fun y => K.mul (d y) (χ (G.mu y x)))

variable (hi : ∀ g (f : A → R), I K w l (fun z => f (G.mu z g)) = I K w l f) (hl : ∀ g (f : A → R), I K w l (fun z => f (G.mu g z)) = I K w l f)

include S hl in
/-- the weight of a pair depends on the ratio only -/
theorem sp_ov (ri : ∀ g x x', r (G.mu g x) (G.mu g x') = r x x') (y z : A) :
    I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (χ (G.mu y x)) (χ (G.mu z x'))))) = sp K G w l χ r (G.mu y (G.iv z)) := by
  rw [← hl (G.iv z) (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (χ (G.mu y x)) (χ (G.mu z x')))))]
  unfold sp
  refine I_cg K w l _ _ (fun x => ?_)
  rw [← hl (G.iv z) (fun x' => K.mul (r (G.mu (G.iv z) x) x') (K.mul (χ (G.mu y (G.mu (G.iv z) x))) (χ (G.mu z x'))))]
  refine I_cg K w l _ _ (fun x' => ?_)
  rw [ri, G.can, S.as]

include S hi hl in
/-- **the sum as a quadratic form** -/
theorem form (ri : ∀ g x x', r (G.mu g x) (G.mu g x') = r x x') :
    I K w l (fun g => K.mul (sp K G w l χ r g) (au K G w l d g)) = I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (tl K G w l χ d x) (tl K G w l χ d x')))) := by
  have a : I K w l (fun g => K.mul (sp K G w l χ r g) (au K G w l d g)) = I K w l (fun y => I K w l (fun z => K.mul (sp K G w l χ r (G.mu y (G.iv z))) (K.mul (d y) (d z)))) :=
    (pair_same K G S w l hi (sp K G w l χ r) d).symm
  rw [a]
  -- all four sums, in the order y, z, x, x'
  have b : ∀ y z, K.mul (sp K G w l χ r (G.mu y (G.iv z))) (K.mul (d y) (d z)) =
      I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x')))))) := fun y z => by
    rw [← sp_ov K G S w l χ r hl ri y z, K.mul_comm, ← I_c]
    refine I_cg K w l _ _ (fun x => ?_)
    rw [← I_c]
    exact I_cg K w l _ _ (fun x' => by lib_ring)
  have c : ∀ x x', K.mul (r x x') (K.mul (tl K G w l χ d x) (tl K G w l χ d x')) =
      I K w l (fun y => I K w l (fun z => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x')))))) := fun x x' => by
    unfold tl
    rw [I_mu, ← I_c]
    exact I_cg K w l _ _ (fun y => (I_c K w l _ _).symm)
  rw [I_cg K w l _ _ (fun y => I_cg K w l _ _ (fun z => b y z)), I_cg K w l _ _ (fun x => I_cg K w l _ _ (fun x' => c x x'))]
  -- y z x x' -> y x z x' -> x y z x' -> x y x' z -> x x' y z
  rw [I_cg K w l _ _ (fun y => I_sw K w l (fun z x => I K w l (fun x' => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x')))))))]
  rw [I_sw K w l (fun y x => I K w l (fun z => I K w l (fun x' => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x')))))))]
  refine I_cg K w l _ _ (fun x => ?_)
  rw [I_cg K w l _ _ (fun y => I_sw K w l (fun z x' => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x'))))))]
  exact I_sw K w l (fun y x' => I K w l (fun z => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x'))))))

include S hi hl in
/-- the weight without spreading -/
theorem form1 : I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d g)) = I K w l (fun x => K.mul (tl K G w l χ d x) (tl K G w l χ d x)) := by
  have a : I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d g)) = I K w l (fun y => I K w l (fun z => K.mul (au K G w l χ (G.mu y (G.iv z))) (K.mul (d y) (d z)))) :=
    (pair_same K G S w l hi (au K G w l χ) d).symm
  rw [a]
  have b : ∀ y z, K.mul (au K G w l χ (G.mu y (G.iv z))) (K.mul (d y) (d z)) = I K w l (fun x => K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x)))) := fun y z => by
    rw [← ov K G S w l hl χ y z, K.mul_comm]
    show K.mul _ (I K w l (fun x => K.mul (χ (G.mu y x)) (χ (G.mu z x)))) = _
    rw [← I_c]
    exact I_cg K w l _ _ (fun x => by lib_ring)
  have c : ∀ x, K.mul (tl K G w l χ d x) (tl K G w l χ d x) = I K w l (fun y => I K w l (fun z => K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x))))) := fun x => by
    unfold tl
    rw [I_mu]
  rw [I_cg K w l _ _ (fun y => I_cg K w l _ _ (fun z => b y z)), I_cg K w l _ _ c]
  rw [I_cg K w l _ _ (fun y => I_sw K w l (fun z x => K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x)))))]
  exact I_sw K w l (fun y x => I K w l (fun z => K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x)))))

/-- a symmetric kernel with row sums at most 1 does not increase squares -/
theorem schur (w0 : ∀ z, O.le K.zero (w z)) (r0 : ∀ x x', O.le K.zero (r x x')) (rs : ∀ x x', r x x' = r x' x) (r1 : ∀ x, O.le (I K w l (r x)) K.one) (f : A → R) :
    O.le (I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (f x) (f x'))))) (I K w l (fun x => K.mul (f x) (f x))) := by
  refine CurlMove.half K O _ _ ?_
  have s : O.le (I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (f x) (f x))))) (I K w l (fun x => K.mul (f x) (f x))) :=
    I_mo K O w l w0 _ _ (fun x => by
      rw [I_cg K w l _ (fun x' => K.mul (K.mul (f x) (f x)) (r x x')) (fun x' => K.mul_comm _ _), I_c]
      exact of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (f x)) (to_sub K O _ _ (r1 x))) (by lib_ring))
  have t : I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (f x') (f x')))) = I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (f x) (f x)))) := by
    rw [I_sw K w l (fun x x' => K.mul (r x x') (K.mul (f x') (f x')))]
    exact I_cg K w l _ _ (fun x => I_cg K w l _ _ (fun x' => by rw [rs x' x]))
  have m := I_mo K O w l w0 (fun x => I K w l (fun x' => K.add (K.mul (r x x') (K.mul (f x) (f x'))) (K.mul (r x x') (K.mul (f x) (f x')))))
    (fun x => I K w l (fun x' => K.add (K.mul (r x x') (K.mul (f x) (f x))) (K.mul (r x x') (K.mul (f x') (f x'))))) (fun x => I_mo K O w l w0 _ _ (fun x' =>
      of_cert K O _ _ _ (O.mul_nonneg _ _ (r0 x x') (TwistGap.sq0 K O (K.add (f x) (K.neg (f x'))))) (by lib_ring)))
  rw [I_cg K w l _ _ (fun x => I_ad K w l _ _), I_ad, I_cg K w l (fun x => I K w l (fun x' => K.add (K.mul (r x x') (K.mul (f x) (f x))) (K.mul (r x x') (K.mul (f x') (f x'))))) _ (fun x => I_ad K w l _ _), I_ad, t] at m
  refine O.le_trans _ _ _ m (of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ s) (to_sub K O _ _ s)) ?_)
  lib_ring

include S hi hl in
/-- **a spread weight gives a smaller sum** -/
theorem mono (w0 : ∀ z, O.le K.zero (w z)) (ri : ∀ g x x', r (G.mu g x) (G.mu g x') = r x x') (r0 : ∀ x x', O.le K.zero (r x x')) (rs : ∀ x x', r x x' = r x' x)
    (r1 : ∀ x, O.le (I K w l (r x)) K.one) :
    O.le (I K w l (fun g => K.mul (sp K G w l χ r g) (au K G w l d g))) (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d g))) := by
  rw [form K G S w l χ d r hi hl ri, form1 K G S w l χ d hi hl]
  exact schur K O w l r w0 r0 rs r1 (tl K G w l χ d)

/-- **what is left**: a property of the weight χ and of the third power only -/
def Push (C : R) : Prop :=
  ∀ f : A → R, (∀ x, O.le K.zero (f x)) → O.le (I K w l (fun g => K.mul (au K G w l χ g) (f (G.mu g (G.mu g g))))) (K.mul C (I K w l (fun g => K.mul (sp K G w l χ r g) (f g))))

include S hi hl in
/-- **Cube from Push** -/
theorem cube (ac : A → A → R) (ex : R → R) (n : Nat) (e0 : ∀ u, O.le K.zero (ex u)) (w0 : ∀ z, O.le K.zero (w z)) (ri : ∀ g x x', r (G.mu g x) (G.mu g x') = r x x')
    (r0 : ∀ x x', O.le K.zero (r x x')) (rs : ∀ x x', r x x' = r x' x) (r1 : ∀ x, O.le (I K w l (r x)) K.one) (C : R) (C0 : O.le K.zero C) (h : Push K O G w l χ r C) :
    AvgLoss.Cube K O G w l ac ex n χ C := by
  have PN := pow_nn K O w (kr ac ex) l w0 (fun x y => e0 _) n
  have a := h (au K G w l (AvgLoss.dia K w l ac ex n)) (fun g => I_nn K O w l w0 _ (fun u => O.mul_nonneg _ _ (PN _ _) (PN _ _)))
  have b := mono K O G S w l χ (AvgLoss.dia K w l ac ex n) r hi hl w0 ri r0 rs r1
  exact O.le_trans _ _ _ a (of_cert K O _ _ _ (O.mul_nonneg _ _ C0 (to_sub K O _ _ b)) (by
    show K.add (K.mul C (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (AvgLoss.dia K w l ac ex n) g)))) _ = _
    lib_ring))

end

end CubeMono

#print axioms CubeMono.I_cg
#print axioms CubeMono.I_sw
#print axioms CubeMono.I_c
#print axioms CubeMono.I_ad
#print axioms CubeMono.I_mo
#print axioms CubeMono.I_nn
#print axioms CubeMono.I_mu
#print axioms CubeMono.sp_ov
#print axioms CubeMono.form
#print axioms CubeMono.form1
#print axioms CubeMono.schur
#print axioms CubeMono.mono
#print axioms CubeMono.cube
