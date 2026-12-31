/-
  ym/FibOne — T45, CL1-b3 (Band0, region of BandP, step 47m-10a): the loss of a fibre from the first and the last steps only.
  The fibre over a fixed value of the holonomies has points y with weights w; the kernel from y to y' in T steps is Σ_z Σ_z' A(y,z) M(z,z') A(y',z'), A the kernel
  of the first a steps, M that of the T - 2 a steps between, z all configurations of the slice.
    mono, val  the sum is monotone in the outer kernels, and for a product u(y) W(z) in the place of A it is u(y) u(y') q, q = Σ_z Σ_z' W(z) M(z,z') W(z')
    lo, up     **u W ≤ A gives h(y,y') ≥ u(y) u(y') q;  A ≤ c u W gives h(y,y) ≤ c² u(y)² q**
    loss       **if u(y) u(y') q ≤ h(y,y') and h(y,y) ≤ C u(y)² q + e(y), Σ w e ≤ δ t, then ((1 - δ) t)² ≤ C² Σ Σ h(y,y')²**, t = Σ w h(y,y)
    fib        both together
  No condition on M except M ≥ 0: in the time between the holonomies move freely, and no determinant on a moving background occurs.
  Near (OPEN for the slice): the kernel of the first a steps is within a factor c of such a product.  In the directions of the fluctuations the frequencies are
  at least of the order of the inverse side, so a of the order of the side times a logarithm is expected to be enough (an estimate, not proved).
  Finite sums over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwBare

namespace FibOne

open YMChain UVRec GaussSum CellLoss
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {Y Z : Type}

/-- the kernel with the outer parts A, B and the middle M -/
def mk3 (l : List Z) (M : Z → Z → R) (a b : Z → R) : R := sm K (fun z => sm K (fun z' => K.mul (K.mul (a z) (M z z')) (b z')) l) l

variable (l : List Z) (M : Z → Z → R) (M0 : ∀ z z', O.le K.zero (M z z'))

include M0 in
theorem mono (a b a' b' : Z → R) (a0 : ∀ z, O.le K.zero (a z)) (b0 : ∀ z, O.le K.zero (b z)) (ha : ∀ z, O.le (a z) (a' z)) (hb : ∀ z, O.le (b z) (b' z)) :
    O.le (mk3 K l M a b) (mk3 K l M a' b') :=
  sm_mo K O (fun z => sm K (fun z' => K.mul (K.mul (a z) (M z z')) (b z')) l) (fun z => sm K (fun z' => K.mul (K.mul (a' z) (M z z')) (b' z')) l) l (fun z _ =>
    sm_mo K O (fun z' => K.mul (K.mul (a z) (M z z')) (b z')) (fun z' => K.mul (K.mul (a' z) (M z z')) (b' z')) l (fun z' _ => by
      have a1 := O.le_trans _ _ _ (a0 z) (ha z)
      refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (ha z)) (M0 z z')) (b0 z'))
        (O.mul_nonneg _ _ (O.mul_nonneg _ _ a1 (M0 z z')) (to_sub K O _ _ (hb z')))) ?_
      generalize a z = p
      generalize a' z = p'
      generalize b z' = r
      generalize b' z' = r'
      generalize M z z' = m
      lib_ring))

theorem val (W : Z → R) (s t : R) : mk3 K l M (fun z => K.mul s (W z)) (fun z => K.mul t (W z)) = K.mul (K.mul s t) (mk3 K l M W W) := by
  have a : ∀ z, sm K (fun z' => K.mul (K.mul (K.mul s (W z)) (M z z')) (K.mul t (W z'))) l = K.mul (K.mul s t) (sm K (fun z' => K.mul (K.mul (W z) (M z z')) (W z')) l) := fun z =>
    (sm_cg K (fun z' => K.mul (K.mul (K.mul s (W z)) (M z z')) (K.mul t (W z'))) (fun z' => K.mul (K.mul s t) (K.mul (K.mul (W z) (M z z')) (W z'))) (fun z' => by
      show K.mul (K.mul (K.mul s (W z)) (M z z')) (K.mul t (W z')) = K.mul (K.mul s t) (K.mul (K.mul (W z) (M z z')) (W z'))
      generalize W z = p
      generalize W z' = r
      generalize M z z' = m
      lib_ring) l).trans (sm_sc K _ _ l)
  exact (sm_cg K (fun z => sm K (fun z' => K.mul (K.mul (K.mul s (W z)) (M z z')) (K.mul t (W z'))) l)
    (fun z => K.mul (K.mul s t) (sm K (fun z' => K.mul (K.mul (W z) (M z z')) (W z')) l)) a l).trans (sm_sc K _ _ l)

variable (A : Y → Z → R) (u : Y → R) (W : Z → R) (u0 : ∀ y, O.le K.zero (u y)) (W0 : ∀ z, O.le K.zero (W z))

include M0 u0 W0 in
/-- **from below** -/
theorem lo (h : ∀ y z, O.le (K.mul (u y) (W z)) (A y z)) (y y' : Y) : O.le (K.mul (K.mul (u y) (u y')) (mk3 K l M W W)) (mk3 K l M (A y) (A y')) := by
  rw [← val K l M W (u y) (u y')]
  exact mono K O l M M0 _ _ _ _ (fun z => O.mul_nonneg _ _ (u0 y) (W0 z)) (fun z => O.mul_nonneg _ _ (u0 y') (W0 z)) (h y) (h y')

include M0 in
/-- **from above** -/
theorem up (A0 : ∀ y z, O.le K.zero (A y z)) (c : R) (h : ∀ y z, O.le (A y z) (K.mul (K.mul c (u y)) (W z))) (y : Y) :
    O.le (mk3 K l M (A y) (A y)) (K.mul (K.mul (K.mul c c) (K.mul (u y) (u y))) (mk3 K l M W W)) := by
  refine O.le_trans _ _ _ (mono K O l M M0 _ _ _ _ (A0 y) (A0 y) (h y) (h y)) (R2aAbs.leq K O _ _ ?_)
  rw [val K l M W (K.mul c (u y)) (K.mul c (u y))]
  generalize mk3 K l M W W = q
  generalize u y = s
  lib_ring

/-- the last step of loss -/
theorem fin (C q δ D ee t U : R) (C0 : O.le K.zero C) (a : O.le t (K.add (K.mul (K.mul C q) U) ee)) (b : O.le (K.mul (K.mul q q) (K.mul U U)) D) (he : O.le ee (K.mul δ t))
    (t0 : O.le K.zero (K.mul (K.add K.one (K.neg δ)) t)) :
    O.le (K.mul (K.mul (K.add K.one (K.neg δ)) t) (K.mul (K.add K.one (K.neg δ)) t)) (K.mul (K.mul C C) D) := by
  have x : O.le (K.mul (K.add K.one (K.neg δ)) t) (K.mul (K.mul C q) U) := of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ he)) (by lib_ring)
  have y := mul2 K O _ _ _ _ t0 t0 x x
  exact O.le_trans _ _ _ y (of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ C0 C0) (to_sub K O _ _ b)) (by lib_ring))

/-- **the loss of the fibre** -/
theorem loss (w : Y → R) (ly : List Y) (w0 : ∀ y, O.le K.zero (w y)) (h : Y → Y → R) (q C δ : R) (e : Y → R) (q0 : O.le K.zero q) (C0 : O.le K.zero C)
    (u0 : ∀ y, O.le K.zero (u y)) (lw : ∀ y y', O.le (K.mul (K.mul (u y) (u y')) q) (h y y')) (uw : ∀ y, O.le (h y y) (K.add (K.mul (K.mul C (K.mul (u y) (u y))) q) (e y)))
    (he : O.le (sm K (fun y => K.mul (w y) (e y)) ly) (K.mul δ (sm K (fun y => K.mul (w y) (h y y)) ly)))
    (t0 : O.le K.zero (K.mul (K.add K.one (K.neg δ)) (sm K (fun y => K.mul (w y) (h y y)) ly))) :
    O.le (K.mul (K.mul (K.add K.one (K.neg δ)) (sm K (fun y => K.mul (w y) (h y y)) ly)) (K.mul (K.add K.one (K.neg δ)) (sm K (fun y => K.mul (w y) (h y y)) ly)))
      (K.mul (K.mul C C) (sm K (fun y => K.mul (w y) (sm K (fun y' => K.mul (w y') (K.mul (h y y') (h y y'))) ly)) ly)) := by
  -- the trace
  have a : O.le (sm K (fun y => K.mul (w y) (h y y)) ly) (K.add (K.mul (K.mul C q) (sm K (fun y => K.mul (w y) (K.mul (u y) (u y))) ly)) (sm K (fun y => K.mul (w y) (e y)) ly)) := by
    refine O.le_trans _ _ _ (sm_mo K O _ (fun y => K.add (K.mul (K.mul C q) (K.mul (w y) (K.mul (u y) (u y)))) (K.mul (w y) (e y))) ly (fun y _ =>
      of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 y) (to_sub K O _ _ (uw y))) (by
        generalize h y y = p
        generalize w y = r
        generalize u y = s
        generalize e y = m
        lib_ring))) (R2aAbs.leq K O _ _ ?_)
    rw [← sm_sc K (K.mul C q) (fun y => K.mul (w y) (K.mul (u y) (u y))) ly]
    exact sm_ad K (fun y => K.mul (K.mul C q) (K.mul (w y) (K.mul (u y) (u y)))) (fun y => K.mul (w y) (e y)) ly
  -- the sum of the squares
  have sq : ∀ y y', O.le (K.mul (K.mul q q) (K.mul (K.mul (u y) (u y)) (K.mul (u y') (u y')))) (K.mul (h y y') (h y y')) := fun y y' => by
    have z := O.mul_nonneg _ _ (O.mul_nonneg _ _ (u0 y) (u0 y')) q0
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (mul2 K O _ _ _ _ z z (lw y y') (lw y y'))
    generalize u y = s
    generalize u y' = s'
    lib_ring
  have b : O.le (K.mul (K.mul q q) (K.mul (sm K (fun y => K.mul (w y) (K.mul (u y) (u y))) ly) (sm K (fun y => K.mul (w y) (K.mul (u y) (u y))) ly)))
      (sm K (fun y => K.mul (w y) (sm K (fun y' => K.mul (w y') (K.mul (h y y') (h y y'))) ly)) ly) := by
    have i : ∀ y, O.le (K.mul (K.mul (K.mul q q) (K.mul (u y) (u y))) (sm K (fun y' => K.mul (w y') (K.mul (u y') (u y'))) ly))
        (sm K (fun y' => K.mul (w y') (K.mul (h y y') (h y y'))) ly) := fun y => by
      rw [← sm_sc K (K.mul (K.mul q q) (K.mul (u y) (u y))) (fun y' => K.mul (w y') (K.mul (u y') (u y'))) ly]
      exact sm_mo K O _ _ ly (fun y' _ => of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 y') (to_sub K O _ _ (sq y y'))) (by
        generalize h y y' = p
        generalize w y' = r
        generalize u y = s
        generalize u y' = s'
        lib_ring))
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (sm_mo K O (fun y => K.mul (w y) (K.mul (K.mul (K.mul q q) (K.mul (u y) (u y))) (sm K (fun y' => K.mul (w y') (K.mul (u y') (u y'))) ly)))
      (fun y => K.mul (w y) (sm K (fun y' => K.mul (w y') (K.mul (h y y') (h y y'))) ly)) ly (fun y _ => of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 y) (to_sub K O _ _ (i y))) (by
        generalize sm K (fun y' => K.mul (w y') (K.mul (h y y') (h y y'))) ly = p
        generalize sm K (fun y' => K.mul (w y') (K.mul (u y') (u y'))) ly = U
        generalize w y = r
        generalize u y = s
        lib_ring)))
    have f : ∀ U : R, K.mul (K.mul q q) (K.mul (sm K (fun y => K.mul (w y) (K.mul (u y) (u y))) ly) U) =
        sm K (fun y => K.mul (w y) (K.mul (K.mul (K.mul q q) (K.mul (u y) (u y))) U)) ly := fun U => by
      have g := sm_sc K (K.mul (K.mul q q) U) (fun y => K.mul (w y) (K.mul (u y) (u y))) ly
      refine Eq.trans ?_ (g.symm.trans (sm_cg K (fun y => K.mul (K.mul (K.mul q q) U) (K.mul (w y) (K.mul (u y) (u y))))
        (fun y => K.mul (w y) (K.mul (K.mul (K.mul q q) (K.mul (u y) (u y))) U)) (fun y => by
          show K.mul (K.mul (K.mul q q) U) (K.mul (w y) (K.mul (u y) (u y))) = K.mul (w y) (K.mul (K.mul (K.mul q q) (K.mul (u y) (u y))) U)
          generalize w y = r
          generalize u y = s
          lib_ring) ly))
      generalize sm K (fun y => K.mul (w y) (K.mul (u y) (u y))) ly = V
      lib_ring
    exact f _
  -- both together
  exact fin K O C q δ _ _ _ _ C0 a b he t0

section
variable (w : Y → R) (ly : List Y)

/-- **the first steps are close to a product (open for the slice)** -/
def Near (c : R) (u : Y → R) (W : Z → R) : Prop :=
  (∀ y, O.le K.zero (u y)) ∧ (∀ z, O.le K.zero (W z)) ∧ (∀ y z, O.le (K.mul (u y) (W z)) (A y z)) ∧ ∀ y z, O.le (A y z) (K.mul (K.mul c (u y)) (W z))

include M0 in
/-- **the loss of the fibre from its first and last steps** -/
theorem fib (h1 : O.le K.zero K.one) (w0 : ∀ y, O.le K.zero (w y)) (A0 : ∀ y z, O.le K.zero (A y z)) (c : R) (c0 : O.le K.zero c) (u : Y → R) (W : Z → R) (N : Near K O A c u W) :
    O.le (K.mul (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly) (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly))
      (K.mul (K.mul (K.mul c c) (K.mul c c)) (sm K (fun y => K.mul (w y) (sm K (fun y' => K.mul (w y') (K.mul (mk3 K l M (A y) (A y')) (mk3 K l M (A y) (A y')))) ly)) ly)) := by
  have p0 : ∀ a b : Z → R, (∀ z, O.le K.zero (a z)) → (∀ z, O.le K.zero (b z)) → O.le K.zero (mk3 K l M a b) := fun a b a0 b0 =>
    sm_nn K O _ l (fun z _ => sm_nn K O _ l (fun z' _ => O.mul_nonneg _ _ (O.mul_nonneg _ _ (a0 z) (M0 z z')) (b0 z')))
  have t0 : O.le K.zero (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly) := sm_nn K O _ ly (fun y _ => O.mul_nonneg _ _ (w0 y) (p0 _ _ (A0 y) (A0 y)))
  have z1 : ∀ t : R, K.mul (K.add K.one (K.neg K.zero)) t = t := fun t => by lib_ring
  have r := loss K O u w ly w0 (fun y y' => mk3 K l M (A y) (A y')) (mk3 K l M W W) (K.mul c c) K.zero (fun _ => K.zero) (p0 _ _ N.2.1 N.2.1) (O.mul_nonneg _ _ c0 c0) N.1
    (fun y y' => lo K O l M M0 A u W N.1 N.2.1 N.2.2.1 y y')
    (fun y => O.le_trans _ _ _ (up K O l M M0 A u W A0 c N.2.2.2 y) (R2aAbs.leq K O _ _ (by
      generalize K.mul (K.mul (K.mul c c) (K.mul (u y) (u y))) (mk3 K l M W W) = s
      lib_ring)))
    (R2aAbs.leq K O _ _ ((sm_cg K (fun y => K.mul (w y) K.zero) (fun y => K.mul K.zero (w y)) (fun y => K.mul_comm _ _) ly).trans ((sm_sc K K.zero w ly).trans (by
      generalize sm K w ly = s
      generalize sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly = s'
      lib_ring))))
    (by
      rw [z1]
      exact t0)
  rw [z1] at r
  exact r
end

end FibOne
#print axioms FibOne.mono
#print axioms FibOne.val
#print axioms FibOne.lo
#print axioms FibOne.up
#print axioms FibOne.fin
#print axioms FibOne.loss
#print axioms FibOne.fib
