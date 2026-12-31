/-
  ym/TwGrow — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 38): the gain minus the cost, summed over a cube of
  modes, grows like the logarithm.
  The mode is k + y with |y|² ≤ 1, the weight is 1/|k + y|⁵, nt = α (|x|² E − (x·e)²) − β (x·e)² the balance of ym/TwAng, E = |e|², D = 2 α − β ≥ 0,
  er = 24 (β + 124 (α + β)), r_j = 1/(j + 1).
    pt5      one orbit at a point with n ≤ |k| ≤ 2 n: the lower bound of ym/TwWgt.orb5 is at least E (D/n³ − er/n⁴)
    shp      on the shell n one has n² ≤ |k|² ≤ 4 n²
    num      (the number of points) × that bound ≥ 24 D E/n − 26 er E (1/(n − 1) − 1/n)
    grow     **24 cube (w nt) (N + 1) ≥ 24 D E (Σ_{j≤N} 1/(j + 1) − 1) − 26 er E − 27 B**
  HYPOTHESES of grow: the lengths |k|, |k + y| and the weights exist for |k|² ≥ 4, and the sum over an orbit is at least −B at the origin and on the first
  shell.  So for β < 2 α the sum is not bounded in N.  By the count by hand α = 3/2, β = 1/2; that these are the constants of the chain, and that the mass
  of the box may be replaced by |k + y|², is not proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwOnion

namespace TwGrow

open YMChain QBinom UVRec GaussLoss GaussSum
open SU2Char (cN)
open TwLog (Hr cb cb_le cb_nn)
open TwAng (sq3 nt)
open TwGroup (pw mul2)
open TwOrb (Orb2)
open TwOrbAll (cube Pt all24)
open TwOnion (On Ed cnt tot)
open TwWgt (tn tn0)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 24 -/
def c24 : R := K.mul (fo K) (K.mul (tw K) (K.add K.one (tw K)))
/-- the constant of the errors -/
def er (α β : R) : R := K.mul (c24 K) (K.add β (K.mul (K.mul (tn K 5) (fo K)) (K.add α β)))

theorem tw0 (h1 : O.le K.zero K.one) : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
theorem fo0 (h1 : O.le K.zero K.one) : O.le K.zero (fo K) := nn_add K O _ _ (tw0 K O h1) (tw0 K O h1)
theorem c240 (h1 : O.le K.zero K.one) : O.le K.zero (c24 K) := O.mul_nonneg _ _ (fo0 K O h1) (O.mul_nonneg _ _ (tw0 K O h1) (nn_add K O _ _ h1 (tw0 K O h1)))
theorem er0 (h1 : O.le K.zero K.one) (α β : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β) : O.le K.zero (er K α β) :=
  O.mul_nonneg _ _ (c240 K O h1) (nn_add K O _ _ b0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (tn0 K O h1 5) (fo0 K O h1)) (nn_add K O _ _ a0 b0)))

/-- **one orbit** -/
theorem pt5 (h1 : O.le K.zero K.one) (E D α β s' T n r w : R) (E0 : O.le K.zero E) (D0 : O.le K.zero D) (a0 : O.le K.zero α) (b0 : O.le K.zero β)
    (s0 : O.le K.zero s') (s1 : O.le s' K.one) (T0 : O.le K.zero T) (w0 : O.le K.zero w) (hw : K.mul w (pw K T 5) = K.one) (r0 : O.le K.zero r) (r1 : O.le r K.one)
    (hr : K.mul n r = K.one) (lo : O.le n T) (hi : O.le T (K.mul (tw K) n)) :
    O.le (K.mul E (K.add (K.mul D (cb K r)) (K.neg (K.mul (er K α β) (K.mul r (cb K r))))))
      (K.mul (K.mul (fo K) w) (K.add (K.mul (tw K) (K.mul D (K.mul (K.mul T T) E)))
        (K.neg (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.add (K.mul β (K.mul s' E))
          (K.mul (K.mul (K.mul (tn K 5) (K.mul (tw K) r)) (K.add α β)) (K.mul (K.add (K.mul T T) s') E))))))) := by
  have p5 : pw K T 5 = K.mul (K.mul T T) (cb K T) := by
    show K.mul (K.mul (K.mul (K.mul (K.mul K.one T) T) T) T) T = _
    unfold cb
    lib_ring
  rw [p5] at hw
  obtain ⟨i, i0, hi1⟩ : ∃ i, O.le K.zero i ∧ K.mul i T = K.one := ⟨K.mul w (K.mul T (cb K T)), O.mul_nonneg _ _ w0 (O.mul_nonneg _ _ T0 (cb_nn K O T T0)), by
    rw [← hw]
    generalize cb K T = c
    lib_ring⟩
  have wA : K.mul w (K.mul T T) = cb K i := by
    have e : cb K i = K.mul (K.mul w (K.mul (K.mul T T) (cb K T))) (cb K i) := by
      rw [hw]
      generalize cb K i = c
      lib_ring
    have f : K.mul (K.mul w (K.mul (K.mul T T) (cb K T))) (cb K i) = K.mul (K.mul w (K.mul T T)) (cb K (K.mul i T)) := by
      unfold cb
      lib_ring
    rw [e, f, hi1]
    generalize K.mul w (K.mul T T) = c
    unfold cb
    lib_ring
  have wB : w = K.mul (K.mul i i) (cb K i) := by
    rw [← wA]
    have f : K.mul (K.mul i i) (K.mul w (K.mul T T)) = K.mul w (K.mul (K.mul i T) (K.mul i T)) := by lib_ring
    rw [f, hi1]
    lib_ring
  have ir : O.le i r := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ i0 r0) (to_sub K O _ _ lo)) ?_
    have f : K.mul (K.mul i r) (K.add T (K.neg n)) = K.add (K.mul r (K.mul i T)) (K.neg (K.mul i (K.mul n r))) := by lib_ring
    rw [f, hi1, hr]
    lib_ring
  have ri : O.le r (K.mul (tw K) i) := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ i0 r0) (to_sub K O _ _ hi)) ?_
    have f : K.mul (K.mul i r) (K.add (K.mul (tw K) n) (K.neg T)) = K.add (K.mul (K.mul (tw K) i) (K.mul n r)) (K.neg (K.mul r (K.mul i T))) := by
      generalize tw K = t
      lib_ring
    rw [f, hi1, hr]
    generalize tw K = t
    lib_ring
  have A0 := cb_nn K O i i0
  have r30 := cb_nn K O r r0
  have f1 : O.le (cb K r) (K.mul (K.mul (fo K) (tw K)) (cb K i)) := O.le_trans _ _ _ (cb_le K O _ _ r0 ri) (R2aAbs.leq K O _ _ (by
    unfold cb fo tw
    lib_ring))
  have f2 : O.le (cb K i) (cb K r) := cb_le K O _ _ i0 ir
  have i1 := O.le_trans _ _ _ ir r1
  have f3 : O.le (K.mul s' w) (K.mul r (cb K r)) := by
    have a : O.le (K.mul s' w) w := of_cert K O _ _ _ (O.mul_nonneg _ _ w0 (to_sub K O _ _ s1)) (by lib_ring)
    have b : O.le (K.mul i i) r := of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ i0 (to_sub K O _ _ i1)) (to_sub K O _ _ ir)) (by lib_ring)
    refine O.le_trans _ _ _ a ?_
    rw [wB]
    exact mul2 K O _ _ _ _ (O.mul_nonneg _ _ i0 i0) A0 b f2
  have f4 : O.le (K.mul r (cb K r)) (cb K r) := of_cert K O _ _ _ (O.mul_nonneg _ _ r30 (to_sub K O _ _ r1)) (by
    generalize cb K r = c
    lib_ring)
  have f5 := O.le_trans _ _ _ f3 f4
  have t0 := tw0 K O h1
  have g0 := nn_add K O _ _ a0 b0
  have m1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ D0 E0) (to_sub K O _ _ f1)
  have m2 := O.mul_nonneg _ _ b0 (to_sub K O _ _ f3)
  have m3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (tn0 K O h1 5) g0) (O.mul_nonneg _ _ t0 r0)) (nn_add K O _ _ (to_sub K O _ _ f2) (to_sub K O _ _ f5))
  refine of_cert K O _ _ _ (nn_add K O _ _ m1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c240 K O h1) E0) (nn_add K O _ _ m2 m3))) ?_
  rw [← wA]
  unfold er c24
  generalize cb K r = c
  generalize tn K 5 = t
  unfold fo tw
  lib_ring

/-! ## the shell -/

theorem pt_sq (h1 : O.le K.zero K.one) (N : Nat) (a : R) (h : Pt K N a) : O.le (K.mul a a) (K.mul (cN K N) (cN K N)) := by
  cases h with
  | inl h =>
    rw [h]
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (TwistGap.sq0 K O (cN K N))
  | inr h =>
    obtain ⟨i, hi, h⟩ := h
    have m := SU2CharExp.cN_mono K O h1 (i + 1) N hi
    have q := mul2 K O _ _ _ _ (SU2CharExp.cN_nn K O h1 (i + 1)) (SU2CharExp.cN_nn K O h1 (i + 1)) m m
    cases h with
    | inl h =>
      rw [h]
      exact q
    | inr h =>
      rw [h]
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) q
      generalize cN K (i + 1) = c
      lib_ring

theorem ed_sq (N : Nat) (a : R) (h : Ed K N a) : K.mul a a = K.mul (cN K (N + 1)) (cN K (N + 1)) := by
  cases h with
  | inl h => rw [h]
  | inr h =>
    rw [h]
    generalize cN K (N + 1) = c
    lib_ring

/-- **the size of a point of the shell** -/
theorem shp (h1 : O.le K.zero K.one) (N : Nat) (a b c : R) (h : On K N a b c) :
    O.le (K.mul (cN K (N + 1)) (cN K (N + 1))) (sq3 K a b c) ∧ O.le (sq3 K a b c) (K.mul (fo K) (K.mul (cN K (N + 1)) (cN K (N + 1)))) := by
  obtain ⟨⟨pa, pb, pc⟩, e⟩ := h
  have qa := pt_sq K O h1 _ a pa
  have qb := pt_sq K O h1 _ b pb
  have qc := pt_sq K O h1 _ c pc
  have n0 := TwistGap.sq0 K O (cN K (N + 1))
  refine ⟨?_, ?_⟩
  · cases e with
    | inl e =>
      rw [← ed_sq K N a e]
      exact of_cert K O _ _ _ (nn_add K O _ _ (TwistGap.sq0 K O b) (TwistGap.sq0 K O c)) (by
        unfold sq3
        lib_ring)
    | inr e =>
      cases e with
      | inl e =>
        rw [← ed_sq K N b e]
        exact of_cert K O _ _ _ (nn_add K O _ _ (TwistGap.sq0 K O a) (TwistGap.sq0 K O c)) (by
          unfold sq3
          lib_ring)
      | inr e =>
        rw [← ed_sq K N c e]
        exact of_cert K O _ _ _ (nn_add K O _ _ (TwistGap.sq0 K O a) (TwistGap.sq0 K O b)) (by
          unfold sq3
          lib_ring)
  · refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ qa) (to_sub K O _ _ qb)) (nn_add K O _ _ (to_sub K O _ _ qc) n0)) ?_
    generalize cN K (N + 1) = n
    unfold sq3 fo tw
    lib_ring

/-- a square root in order -/
theorem rt (h1 : O.le K.zero K.one) (n T : R) (n1 : O.le K.one n) (T0 : O.le K.zero T) (h : O.le (K.mul n n) (K.mul T T)) : O.le n T := by
  cases O.le_total n T with
  | inl g => exact g
  | inr g =>
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h) (O.mul_nonneg _ _ (to_sub K O _ _ g) (nn_add K O _ _ (to_sub K O _ _ n1) T0))) ?_
    lib_ring

/-! ## the sum -/

/-- **the sum over one shell** -/
theorem num (h1 : O.le K.zero K.one) (E D e m p r : R) (E0 : O.le K.zero E) (D0 : O.le K.zero D) (e0 : O.le K.zero e) (r0 : O.le K.zero r) (r1 : O.le r K.one)
    (p0 : O.le K.zero p) (hr : K.mul (K.add m K.one) r = K.one) (hp : K.mul m p = K.one) :
    O.le (K.add (K.mul (c24 K) (K.mul (K.mul D E) r)) (K.neg (K.mul (K.mul (K.add (c24 K) (tw K)) (K.mul e E)) (K.add p (K.neg r)))))
      (K.mul (K.add (K.mul (c24 K) (K.mul (K.add m K.one) (K.add m K.one))) (tw K)) (K.mul E (K.add (K.mul D (cb K r)) (K.neg (K.mul e (K.mul r (cb K r))))))) := by
  have pr : K.add p (K.neg r) = K.mul p r := by
    have f : K.mul p r = K.add (K.mul p (K.mul (K.add m K.one) r)) (K.neg (K.mul r (K.mul m p))) := by lib_ring
    rw [f, hr, hp]
    lib_ring
  have q : O.le r p := of_cert K O _ _ _ (O.mul_nonneg _ _ p0 r0) pr
  have t0 := tw0 K O h1
  have ee := O.mul_nonneg _ _ e0 E0
  have a1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 (O.mul_nonneg _ _ D0 E0)) (cb_nn K O r r0)
  have a2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ (c240 K O h1) t0) ee) (O.mul_nonneg _ _ r0 (to_sub K O _ _ q))
  have z : K.mul r (K.add p (K.neg r)) = K.add (K.mul p r) (K.neg (K.mul r r)) := by lib_ring
  rw [z] at a2
  have a3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 ee) (O.mul_nonneg _ _ (O.mul_nonneg _ _ r0 r0) (O.mul_nonneg _ _ (to_sub K O _ _ r1) (nn_add K O _ _ h1 r0)))
  refine of_cert K O _ _ _ (nn_add K O _ _ a1 (nn_add K O _ _ a2 a3)) ?_
  rw [pr]
  have g : K.mul (K.add (K.mul (c24 K) (K.mul (K.add m K.one) (K.add m K.one))) (tw K)) (K.mul E (K.add (K.mul D (cb K r)) (K.neg (K.mul e (K.mul r (cb K r)))))) =
      K.mul E (K.add (K.mul D (K.add (K.mul (c24 K) (K.mul (K.mul (K.mul (K.add m K.one) r) (K.mul (K.add m K.one) r)) r)) (K.mul (tw K) (cb K r))))
        (K.neg (K.mul e (K.add (K.mul (c24 K) (K.mul (K.mul (K.mul (K.add m K.one) r) (K.mul (K.add m K.one) r)) (K.mul r r))) (K.mul (tw K) (K.mul r (cb K r))))))) := by
    generalize K.add m K.one = n
    generalize c24 K = c
    generalize tw K = t
    unfold cb
    lib_ring
  rw [g, hr]
  generalize c24 K = c
  generalize tw K = t
  unfold cb
  lib_ring

variable (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j))

include hr r0 in
theorem r_le (h1 : O.le K.zero K.one) (j : Nat) : O.le (r j) K.one := by
  have e := hr j
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 j) (r0 j)) ?_
  rw [← e]
  show K.add (K.mul (K.add K.one (cN K j)) (r j)) (K.neg (r j)) = _
  generalize cN K j = n
  generalize r j = u
  lib_ring

/-- the bounds of the shells -/
def gj (E D e B : R) : Nat → R
  | 0 => K.neg B
  | j + 1 => K.mul E (K.add (K.mul D (cb K (r (j + 1)))) (K.neg (K.mul e (K.mul (r (j + 1)) (cb K (r (j + 1)))))))

include hr r0 in
theorem sums (h1 : O.le K.zero K.one) (E D e B : R) (E0 : O.le K.zero E) (D0 : O.le K.zero D) (e0 : O.le K.zero e) : ∀ N,
    O.le (K.add (K.mul (c24 K) (K.mul (K.mul D E) (K.add (Hr K r (N + 1)) (K.neg K.one))))
        (K.add (K.neg (K.mul (K.mul (K.add (c24 K) (tw K)) (K.mul e E)) (K.add K.one (K.neg (r N))))) (K.neg (K.mul (K.add (c24 K) (tw K)) B))))
      (Hr K (fun j => K.mul (cnt K j) (gj K r E D e B j)) (N + 1))
  | 0 => by
    have e1 : r 0 = K.one := by
      rw [← hr 0]
      show r 0 = K.mul (K.add K.one K.zero) (r 0)
      generalize r 0 = u
      lib_ring
    show O.le (K.add (K.mul (c24 K) (K.mul (K.mul D E) (K.add (K.add K.zero (r 0)) (K.neg K.one)))) _)
      (K.add K.zero (K.mul (K.add (K.mul (c24 K) (K.mul (K.add K.zero K.one) (K.add K.zero K.one))) (tw K)) (K.neg B)))
    rw [e1]
    refine R2aAbs.leq K O _ _ ?_
    generalize c24 K = c
    generalize tw K = t
    lib_ring
  | N + 1 => by
    have a := sums h1 E D e B E0 D0 e0 N
    have cm : ∀ j, K.mul (K.add (cN K j) K.one) (r j) = K.one := fun j => by
      refine Eq.trans ?_ (hr j)
      show _ = K.mul (K.add K.one (cN K j)) (r j)
      generalize cN K j = n
      lib_ring
    have b := num K O h1 E D e (cN K (N + 1)) (r N) (r (N + 1)) E0 D0 e0 (r0 (N + 1)) (r_le K O r hr r0 h1 (N + 1)) (r0 N) (cm (N + 1)) (hr N)
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.add_le_add _ _ _ _ a b)
    show K.add (K.mul (c24 K) (K.mul (K.mul D E) (K.add (K.add (Hr K r (N + 1)) (r (N + 1))) (K.neg K.one)))) _ = _
    generalize Hr K r (N + 1) = h
    generalize r (N + 1) = u
    generalize r N = v
    generalize c24 K = c
    generalize tw K = t
    lib_ring

include hr r0 in
/-- **the balance grows like the logarithm** -/
theorem grow (h1 : O.le K.zero K.one) (d1 d2 d3 α β B : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β) (D0 : O.le K.zero (K.add (K.add α α) (K.neg β)))
    (y1 y2 y3 : R) (hy : O.le (sq3 K y1 y2 y3) K.one) (S W : R → R → R → R)
    (hT : ∀ a b c, O.le (fo K) (sq3 K a b c) → ∃ T w, (O.le K.zero T ∧ K.mul T T = sq3 K a b c) ∧ O.le K.zero w ∧ K.mul w (pw K T 5) = K.one)
    (hS : ∀ a b c, O.le (fo K) (sq3 K a b c) → O.le K.zero (S a b c) ∧ K.mul (S a b c) (S a b c) = sq3 K (K.add a y1) (K.add b y2) (K.add c y3))
    (hW : ∀ a b c, O.le (fo K) (sq3 K a b c) → O.le K.zero (W a b c) ∧ K.mul (W a b c) (pw K (S a b c) 5) = K.one)
    (F : R → R → R → R) (hF : F = fun a b c => K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3)))
    (o0 : O.le (K.neg B) (Orb2 K F K.zero K.zero K.zero)) (o1 : ∀ a b c, On K 0 a b c → O.le (K.neg B) (Orb2 K F a b c)) (N : Nat) :
    O.le (K.add (K.neg B) (K.add (K.mul (c24 K) (K.mul (K.mul (K.add (K.add α α) (K.neg β)) (sq3 K d1 d2 d3)) (K.add (Hr K r (N + 1)) (K.neg K.one))))
        (K.add (K.neg (K.mul (K.mul (K.add (c24 K) (tw K)) (K.mul (er K α β) (sq3 K d1 d2 d3))) (K.add K.one (K.neg (r N))))) (K.neg (K.mul (K.add (c24 K) (tw K)) B)))))
      (K.mul (c24 K) (cube K F (N + 1))) := by
  have E0 : O.le K.zero (sq3 K d1 d2 d3) := nn_add K O _ _ (TwistGap.sq0 K O d1) (nn_add K O _ _ (TwistGap.sq0 K O d2) (TwistGap.sq0 K O d3))
  have y0 : O.le K.zero (sq3 K y1 y2 y3) := nn_add K O _ _ (TwistGap.sq0 K O y1) (nn_add K O _ _ (TwistGap.sq0 K O y2) (TwistGap.sq0 K O y3))
  have key : ∀ j, j < N + 1 → ∀ a b c, On K j a b c → O.le (gj K r (sq3 K d1 d2 d3) (K.add (K.add α α) (K.neg β)) (er K α β) B j) (Orb2 K F a b c) := by
    intro j _ a b c h
    cases j with
    | zero => exact o1 a b c h
    | succ j =>
      obtain ⟨l1, l2⟩ := shp K O h1 (j + 1) a b c h
      have n2 : O.le (tw K) (cN K (j + 1 + 1)) := by
        refine of_cert K O _ _ _ (SU2CharExp.cN_nn K O h1 j) ?_
        show K.add (K.add K.one (K.add K.one (cN K j))) (K.neg (tw K)) = _
        generalize cN K j = n
        unfold tw
        lib_ring
      have n1 : O.le K.one (cN K (j + 1 + 1)) := O.le_trans _ _ _ (of_cert K O _ _ _ h1 (by
        unfold tw
        lib_ring)) n2
      have t0 := tw0 K O h1
      have big : ∀ s, sq3 K a b c = s → O.le (fo K) s := fun s hs => by
        rw [← hs]
        refine O.le_trans _ _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (mul2 K O _ _ _ _ t0 t0 n2 n2)) l1
        unfold fo tw
        lib_ring
      obtain ⟨T, w, ⟨T0, TT⟩, w0, hw⟩ := hT a b c (big _ rfl)
      have lo : O.le (cN K (j + 1 + 1)) T := rt K O h1 _ T n1 T0 (by rw [TT]; exact l1)
      have tn1 : O.le K.one (K.mul (tw K) (cN K (j + 1 + 1))) := by
        refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ n1) (O.le_trans _ _ _ h1 n1)) ?_
        generalize cN K (j + 1 + 1) = n
        unfold tw
        lib_ring
      have hi : O.le T (K.mul (tw K) (cN K (j + 1 + 1))) := by
        refine TwLog.root K O _ _ h1 tn1 ?_
        rw [TT]
        refine O.le_trans _ _ _ l2 (R2aAbs.leq K O _ _ ?_)
        generalize cN K (j + 1 + 1) = n
        unfold fo tw
        lib_ring
      have rn := hr (j + 1)
      have ρ0 := r0 (j + 1)
      have ρ1 := r_le K O r hr r0 h1 (j + 1)
      have e0 := O.mul_nonneg _ _ t0 ρ0
      have rb : O.le (tw K) (K.mul (K.mul (tw K) (r (j + 1))) T) := by
        refine of_cert K O _ _ _ (O.mul_nonneg _ _ e0 (to_sub K O _ _ lo)) ?_
        revert rn
        generalize cN K (j + 1 + 1) = n
        generalize r (j + 1) = u
        generalize tw K = t
        intro rn
        have f : K.mul (K.mul t u) (K.add T (K.neg n)) = K.add (K.mul (K.mul t u) T) (K.neg (K.mul t (K.mul n u))) := by lib_ring
        rw [f, rn]
        lib_ring
      have e1 : O.le (K.mul (tw K) (r (j + 1))) K.one := by
        refine of_cert K O _ _ _ (O.mul_nonneg _ _ ρ0 (to_sub K O _ _ n2)) ?_
        revert rn
        generalize cN K (j + 1 + 1) = n
        generalize r (j + 1) = u
        generalize tw K = t
        intro rn
        have f : K.mul u (K.add n (K.neg t)) = K.add (K.mul n u) (K.neg (K.mul t u)) := by lib_ring
        rw [f, rn]
      have q := TwWgt.orb5 K O (K.mul (tw K) (r (j + 1))) e0 e1 h1 d1 d2 d3 α β a0 b0 y1 y2 y3 a b c T w hy TT T0 w0 hw rb S W
        (fun a' b' c' hs => hS a' b' c' (big _ hs.symm)) (fun a' b' c' hs => hW a' b' c' (big _ hs.symm))
      have p := pt5 K O h1 (sq3 K d1 d2 d3) (K.add (K.add α α) (K.neg β)) α β (sq3 K y1 y2 y3) T (cN K (j + 1 + 1)) (r (j + 1)) w E0 D0 a0 b0 y0 hy T0 w0 hw ρ0 ρ1 rn lo hi
      rw [TT] at p
      rw [hF]
      exact O.le_trans _ _ _ p q
  have t := tot K O (Orb2 K F) (gj K r (sq3 K d1 d2 d3) (K.add (K.add α α) (K.neg β)) (er K α β) B) (N + 1) key
  rw [all24] at t
  exact O.le_trans _ _ _ (O.add_le_add _ _ _ _ o0 (sums K O r hr r0 h1 _ _ _ B E0 D0 (er0 K O h1 α β a0 b0) N)) t

end TwGrow
#print axioms TwGrow.tw0
#print axioms TwGrow.fo0
#print axioms TwGrow.c240
#print axioms TwGrow.er0
#print axioms TwGrow.pt5
#print axioms TwGrow.pt_sq
#print axioms TwGrow.ed_sq
#print axioms TwGrow.shp
#print axioms TwGrow.rt
#print axioms TwGrow.num
#print axioms TwGrow.r_le
#print axioms TwGrow.sums
#print axioms TwGrow.grow
