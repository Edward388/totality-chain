/-
  ym/TwDiag — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 86): the hypotheses of ym/TwPivs from the chords.
  The diagonal at the site j is 2 + |a_j|², a_j the chord vector of the mode for the first background and a_j + d_j for the second.  m is a lower bound of
  |a_j|² and of |a_j + d_j|², μ m an upper bound of |a_j|², and |d_j|² ≤ β² |a_j|².  κ is the small root of κ (2 + m) = 1 + κ², w = 1 − κ, k κ = 1.
    wsq      **w² = κ m**
    dif      ||a + d|² − |a|²| ≤ (2 β + β²) |a|²
    dlt      **the diagonals differ by at most δ w² with δ = k μ (2 β + β²)**
    low      the pivots which start with the last diagonal are at least k = 1/κ; coe  so the coefficients are between 0 and κ
    sizes    **hence (c'_j − c_j)² ≤ (δ w)² for every j**, without a hypothesis on pivots or coefficients except c_j r_j = 1
  So the relative change of the coefficients is a multiple of β, the size of the background relative to the chord, whatever the side of the box is.
  Left as hypotheses: the bounds m, μ, β for the chords, and links equal to 1.  The coupling of the two polarisations (the term with 4 n nᵀ) is not in this
  diagonal.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwPivs

namespace TwDiag

open YMChain QBinom UVRec GaussLoss
open TwAng (sq3)
open TwPivs (Ab)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **the gap of the root** -/
theorem wsq (κ m : R) (h : K.mul κ (K.add (tw K) m) = K.add K.one (K.mul κ κ)) : K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ)) = K.mul κ m := by
  have e : K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ)) = K.add (K.add K.one (K.mul κ κ)) (K.neg (K.mul (tw K) κ)) := by
    unfold tw
    lib_ring
  rw [e, ← h]
  unfold tw
  lib_ring

/-- **the change of the square of the chord** -/
theorem dif (a1 a2 a3 d1 d2 d3 β j : R) (b0 : O.le K.zero β) (j0 : O.le K.zero j) (hj : K.mul j β = K.one)
    (hd : O.le (sq3 K d1 d2 d3) (K.mul (K.mul β β) (sq3 K a1 a2 a3))) :
    Ab K O (K.add (sq3 K (K.add a1 d1) (K.add a2 d2) (K.add a3 d3)) (K.neg (sq3 K a1 a2 a3))) (K.mul (K.add (K.mul (tw K) β) (K.mul β β)) (sq3 K a1 a2 a3)) := by
  have p := O.mul_nonneg _ _ j0 (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (TwistGap.sq0 K O (K.add (K.mul β a1) (K.neg d1))) (TwistGap.sq0 K O (K.add (K.mul β a2) (K.neg d2))))
    (TwistGap.sq0 K O (K.add (K.mul β a3) (K.neg d3)))) (to_sub K O _ _ hd))
  have q := O.mul_nonneg _ _ j0 (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (TwistGap.sq0 K O (K.add (K.mul β a1) d1)) (TwistGap.sq0 K O (K.add (K.mul β a2) d2)))
    (TwistGap.sq0 K O (K.add (K.mul β a3) d3))) (to_sub K O _ _ hd))
  have s : O.le K.zero (sq3 K d1 d2 d3) := by
    unfold TwAng.sq3
    exact nn_add K O _ _ (TwistGap.sq0 K O d1) (nn_add K O _ _ (TwistGap.sq0 K O d2) (TwistGap.sq0 K O d3))
  have s' : O.le K.zero (sq3 K a1 a2 a3) := by
    unfold TwAng.sq3
    exact nn_add K O _ _ (TwistGap.sq0 K O a1) (nn_add K O _ _ (TwistGap.sq0 K O a2) (TwistGap.sq0 K O a3))
  have b2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ b0 b0) s'
  have ep : K.mul j (K.add (K.add (K.add (K.mul (K.add (K.mul β a1) (K.neg d1)) (K.add (K.mul β a1) (K.neg d1))) (K.mul (K.add (K.mul β a2) (K.neg d2)) (K.add (K.mul β a2) (K.neg d2))))
      (K.mul (K.add (K.mul β a3) (K.neg d3)) (K.add (K.mul β a3) (K.neg d3)))) (K.add (K.mul (K.mul β β) (sq3 K a1 a2 a3)) (K.neg (sq3 K d1 d2 d3)))) =
      K.mul (K.mul j β) (K.add (K.mul (K.mul (tw K) β) (sq3 K a1 a2 a3)) (K.neg (K.mul (tw K) (K.add (K.add (K.mul a1 d1) (K.mul a2 d2)) (K.mul a3 d3))))) := by
    unfold TwAng.sq3 tw
    lib_ring
  have eq : K.mul j (K.add (K.add (K.add (K.mul (K.add (K.mul β a1) d1) (K.add (K.mul β a1) d1)) (K.mul (K.add (K.mul β a2) d2) (K.add (K.mul β a2) d2)))
      (K.mul (K.add (K.mul β a3) d3) (K.add (K.mul β a3) d3))) (K.add (K.mul (K.mul β β) (sq3 K a1 a2 a3)) (K.neg (sq3 K d1 d2 d3)))) =
      K.mul (K.mul j β) (K.add (K.mul (K.mul (tw K) β) (sq3 K a1 a2 a3)) (K.mul (tw K) (K.add (K.add (K.mul a1 d1) (K.mul a2 d2)) (K.mul a3 d3)))) := by
    unfold TwAng.sq3 tw
    lib_ring
  rw [ep, hj] at p
  rw [eq, hj] at q
  constructor
  · refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ q s) b2) ?_
    unfold TwAng.sq3 tw
    lib_ring
  · refine of_cert K O _ _ _ (nn_add K O _ _ p (to_sub K O _ _ hd)) ?_
    unfold TwAng.sq3 tw
    lib_ring

/-- **the diagonals** -/
theorem dlt (a1 a2 a3 d1 d2 d3 β j κ k m μ : R) (b0 : O.le K.zero β) (j0 : O.le K.zero j) (hj : K.mul j β = K.one)
    (hd : O.le (sq3 K d1 d2 d3) (K.mul (K.mul β β) (sq3 K a1 a2 a3))) (hM : O.le (sq3 K a1 a2 a3) (K.mul μ m)) (h1 : O.le K.zero K.one)
    (h : K.mul κ (K.add (tw K) m) = K.add K.one (K.mul κ κ)) (hk : K.mul k κ = K.one) :
    Ab K O (K.add (K.add (tw K) (sq3 K (K.add a1 d1) (K.add a2 d2) (K.add a3 d3))) (K.neg (K.add (tw K) (sq3 K a1 a2 a3))))
      (K.mul (K.mul (K.mul k μ) (K.add (K.mul (tw K) β) (K.mul β β))) (K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ)))) := by
  have z0 : O.le K.zero (K.add (K.mul (tw K) β) (K.mul β β)) := nn_add K O _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 h1) b0) (O.mul_nonneg _ _ b0 b0)
  have a := TwPivs.wid K O _ _ (K.mul (K.add (K.mul (tw K) β) (K.mul β β)) (K.mul μ m)) (dif K O a1 a2 a3 d1 d2 d3 β j b0 j0 hj hd)
    (of_cert K O _ _ _ (O.mul_nonneg _ _ z0 (to_sub K O _ _ hM)) (by lib_ring))
  have e : K.mul (K.mul (K.mul k μ) (K.add (K.mul (tw K) β) (K.mul β β))) (K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ))) = K.mul (K.add (K.mul (tw K) β) (K.mul β β)) (K.mul μ m) := by
    rw [wsq K κ m h]
    have f : K.mul (K.mul (K.mul k μ) (K.add (K.mul (tw K) β) (K.mul β β))) (K.mul κ m) = K.mul (K.mul k κ) (K.mul (K.add (K.mul (tw K) β) (K.mul β β)) (K.mul μ m)) := by lib_ring
    rw [f, hk]
    exact K.one_mul _
  have g : K.add (K.add (tw K) (sq3 K (K.add a1 d1) (K.add a2 d2) (K.add a3 d3))) (K.neg (K.add (tw K) (sq3 K a1 a2 a3))) =
      K.add (sq3 K (K.add a1 d1) (K.add a2 d2) (K.add a3 d3)) (K.neg (sq3 K a1 a2 a3)) := by
    generalize sq3 K (K.add a1 d1) (K.add a2 d2) (K.add a3 d3) = x
    generalize sq3 K a1 a2 a3 = y
    generalize tw K = t
    lib_ring
  rw [e, g]
  exact a

/-- a coefficient with a large pivot is small -/
theorem coe (c r κ k : R) (c0 : O.le K.zero c) (k0 : O.le K.zero κ) (hk : K.mul k κ = K.one) (h : K.mul c r = K.one) (hr : O.le k r) : O.le c κ := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 k0) (to_sub K O _ _ hr)) ?_
  have e : K.mul (K.mul c κ) (K.add r (K.neg k)) = K.add (K.mul κ (K.mul c r)) (K.neg (K.mul c (K.mul k κ))) := by lib_ring
  rw [e, h, hk]
  lib_ring

/-- **the pivots stay above 1/κ** -/
theorem low (p r c : Nat → R) (κ k m : R) (k0 : O.le K.zero κ) (hk : K.mul k κ = K.one) (h : K.mul κ (K.add (tw K) m) = K.add K.one (K.mul κ κ))
    (hp : ∀ j, O.le (K.add (tw K) m) (p j)) (h0 : r 0 = p 0) (hr : ∀ j, r (j + 1) = K.add (p (j + 1)) (K.neg (c j))) (hc : ∀ j, K.mul (c j) (r j) = K.one)
    (c0 : ∀ j, O.le K.zero (c j)) : ∀ j, O.le k (r j) := by
  have e : K.add (tw K) m = K.add k κ := by
    have a : K.add (tw K) m = K.mul k (K.mul κ (K.add (tw K) m)) := by
      have b : K.mul k (K.mul κ (K.add (tw K) m)) = K.mul (K.mul k κ) (K.add (tw K) m) := by lib_ring
      rw [b, hk]
      exact (K.one_mul _).symm
    rw [a, h]
    have b : K.mul k (K.add K.one (K.mul κ κ)) = K.add k (K.mul (K.mul k κ) κ) := by lib_ring
    rw [b, hk]
    lib_ring
  intro j
  induction j with
  | zero =>
    rw [h0]
    refine O.le_trans _ _ _ ?_ (hp 0)
    rw [e]
    exact of_cert K O _ _ _ k0 (by lib_ring)
  | succ j ih =>
    have a := coe K O (c j) (r j) κ k (c0 j) k0 hk (hc j) ih
    have b := hp (j + 1)
    rw [e] at b
    rw [hr]
    exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ b)) (by lib_ring)

/-- **the sizes** -/
theorem sizes (a1 a2 a3 d1 d2 d3 r r' c c' : Nat → R) (β j κ k m μ : R) (h1 : O.le K.zero K.one) (b0 : O.le K.zero β) (j0 : O.le K.zero j) (hj : K.mul j β = K.one)
    (hd : ∀ t, O.le (sq3 K (d1 t) (d2 t) (d3 t)) (K.mul (K.mul β β) (sq3 K (a1 t) (a2 t) (a3 t)))) (hM : ∀ t, O.le (sq3 K (a1 t) (a2 t) (a3 t)) (K.mul μ m))
    (hm : ∀ t, O.le m (sq3 K (a1 t) (a2 t) (a3 t))) (hm' : ∀ t, O.le m (sq3 K (K.add (a1 t) (d1 t)) (K.add (a2 t) (d2 t)) (K.add (a3 t) (d3 t))))
    (k0 : O.le K.zero κ) (kk : O.le K.zero k) (k1 : O.le κ K.one) (u0 : O.le K.zero μ) (h : K.mul κ (K.add (tw K) m) = K.add K.one (K.mul κ κ)) (hk : K.mul k κ = K.one)
    (r0 : r 0 = K.add (tw K) (sq3 K (a1 0) (a2 0) (a3 0))) (r0' : r' 0 = K.add (tw K) (sq3 K (K.add (a1 0) (d1 0)) (K.add (a2 0) (d2 0)) (K.add (a3 0) (d3 0))))
    (hr : ∀ t, r (t + 1) = K.add (K.add (tw K) (sq3 K (a1 (t + 1)) (a2 (t + 1)) (a3 (t + 1)))) (K.neg (c t)))
    (hr' : ∀ t, r' (t + 1) = K.add (K.add (tw K) (sq3 K (K.add (a1 (t + 1)) (d1 (t + 1))) (K.add (a2 (t + 1)) (d2 (t + 1))) (K.add (a3 (t + 1)) (d3 (t + 1))))) (K.neg (c' t)))
    (hc : ∀ t, K.mul (c t) (r t) = K.one) (hc' : ∀ t, K.mul (c' t) (r' t) = K.one) (c0 : ∀ t, O.le K.zero (c t)) (c0' : ∀ t, O.le K.zero (c' t)) (t : Nat) :
    O.le (K.mul (K.add (c' t) (K.neg (c t))) (K.add (c' t) (K.neg (c t))))
      (K.mul (K.mul (K.mul (K.mul k μ) (K.add (K.mul (tw K) β) (K.mul β β))) (K.add K.one (K.neg κ))) (K.mul (K.mul (K.mul k μ) (K.add (K.mul (tw K) β) (K.mul β β))) (K.add K.one (K.neg κ)))) := by
  have w0 := to_sub K O _ _ k1
  have δ0 : O.le K.zero (K.mul (K.mul k μ) (K.add (K.mul (tw K) β) (K.mul β β))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ kk u0) (nn_add K O _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 h1) b0) (O.mul_nonneg _ _ b0 b0))
  have lo := low K O (fun t => K.add (tw K) (sq3 K (a1 t) (a2 t) (a3 t))) r c κ k m k0 hk h (fun t => O.add_le_add _ _ _ _ (O.le_refl _) (hm t)) r0 hr hc c0
  have lo' := low K O (fun t => K.add (tw K) (sq3 K (K.add (a1 t) (d1 t)) (K.add (a2 t) (d2 t)) (K.add (a3 t) (d3 t)))) r' c' κ k m k0 hk h
    (fun t => O.add_le_add _ _ _ _ (O.le_refl _) (hm' t)) r0' hr' hc' c0'
  have D : ∀ t, _ := fun t => dlt K O (a1 t) (a2 t) (a3 t) (d1 t) (d2 t) (d3 t) β j κ k m μ b0 j0 hj (hd t) (hM t) h1 h hk
  refine TwPivs.cd K O (fun t => K.add (tw K) (sq3 K (a1 t) (a2 t) (a3 t))) (fun t => K.add (tw K) (sq3 K (K.add (a1 t) (d1 t)) (K.add (a2 t) (d2 t)) (K.add (a3 t) (d3 t))))
    r r' c c' κ _ k1 δ0 hr hr' hc hc' c0 (fun t => coe K O _ _ κ k (c0 t) k0 hk (hc t) (lo t)) c0' (fun t => coe K O _ _ κ k (c0' t) k0 hk (hc' t) (lo' t)) (fun t => D (t + 1)) ?_ t
  have z := D 0
  rw [← r0, ← r0'] at z
  refine TwPivs.wid K O _ _ _ z ?_
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ δ0 w0) k0) (by lib_ring)

end TwDiag
#print axioms TwDiag.wsq
#print axioms TwDiag.dif
#print axioms TwDiag.dlt
#print axioms TwDiag.coe
#print axioms TwDiag.low
#print axioms TwDiag.sizes
