/-
  ym/TwPivs — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 85): the sizes which ym/TwRel needs, from the change of
  the diagonal alone.
  Two chains with links 1 and the diagonals p_j, p'_j; j counts the sites from the far end, so the pivots satisfy r_{j+1} = p_{j+1} − c_j, c_j r_j = 1.
  0 ≤ c, c' ≤ κ ≤ 1, w = 1 − κ, i w = 1.  The diagonals differ by at most δ w².
    pv       **|r'_j − r_j| ≤ δ w for every j**, if this holds at j = 0
    cd       (c'_j − c_j)² ≤ (δ w)²
    sd       (s_j − 1)² ≤ (δ w)² for s_j ≥ 0 with s_j² r'_j = r_j
    rl       (δ w)² i² = δ²: the relative change of the coefficients is δ
    fin      with these sizes the factor of ym/TwRel.rel is (δw)² + 2 (δ² + (δw)²)
  So the map moves the field by a part of the form which is bounded by a multiple of δ² (w ≤ 1), without the length of the chain.  For a mode with the vector
  k, the diagonal 2 + |a|² and a background which moves a by b, δ is of the size |b|/|a| (estimate by hand; not proved here).  Links which differ from 1 are not
  treated.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwArcs

namespace TwPivs

open YMChain QBinom UVRec GaussLoss

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- −D ≤ x ≤ D -/
def Ab (x D : R) : Prop := O.le (K.neg D) x ∧ O.le x D

theorem ab2 (x D : R) (h : Ab K O x D) : O.le (K.mul x x) (K.mul D D) :=
  of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h.1) (to_sub K O _ _ h.2)) (by lib_ring)

/-- a contraction keeps the bound -/
theorem ctr (x D q : R) (q0 : O.le K.zero q) (h : Ab K O x D) : Ab K O (K.mul q x) (K.mul q D) :=
  ⟨of_cert K O _ _ _ (O.mul_nonneg _ _ q0 (to_sub K O _ _ h.1)) (by lib_ring), of_cert K O _ _ _ (O.mul_nonneg _ _ q0 (to_sub K O _ _ h.2)) (by lib_ring)⟩

theorem wid (x D D' : R) (h : Ab K O x D) (hD : O.le D D') : Ab K O x D' :=
  ⟨of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h.1) (to_sub K O _ _ hD)) (by lib_ring), O.le_trans _ _ _ h.2 hD⟩

/-- 0 ≤ c c' ≤ κ -/
theorem cc1 (c c' κ : R) (k1 : O.le κ K.one) (c0 : O.le K.zero c) (ck : O.le c κ) (c0' : O.le K.zero c') (ck' : O.le c' κ) :
    O.le K.zero (K.mul c c') ∧ O.le (K.mul c c') κ :=
  ⟨O.mul_nonneg _ _ c0 c0', of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ c0 (to_sub K O _ _ (O.le_trans _ _ _ ck' k1))) (to_sub K O _ _ ck)) (by lib_ring)⟩

/-- the change of the coefficient -/
theorem dc (c c' r r' : R) (h : K.mul c r = K.one) (h' : K.mul c' r' = K.one) : K.add c' (K.neg c) = K.neg (K.mul (K.mul c c') (K.add r' (K.neg r))) := by
  have e : K.neg (K.mul (K.mul c c') (K.add r' (K.neg r))) = K.add (K.mul c' (K.mul c r)) (K.neg (K.mul c (K.mul c' r'))) := by lib_ring
  rw [e, h, h']
  lib_ring

section
variable (p p' r r' c c' : Nat → R) (κ δ : R) (k1 : O.le κ K.one) (d0 : O.le K.zero δ)
  (hr : ∀ j, r (j + 1) = K.add (p (j + 1)) (K.neg (c j))) (hr' : ∀ j, r' (j + 1) = K.add (p' (j + 1)) (K.neg (c' j)))
  (h : ∀ j, K.mul (c j) (r j) = K.one) (h' : ∀ j, K.mul (c' j) (r' j) = K.one)
  (c0 : ∀ j, O.le K.zero (c j)) (ck : ∀ j, O.le (c j) κ) (c0' : ∀ j, O.le K.zero (c' j)) (ck' : ∀ j, O.le (c' j) κ)
  (hp : ∀ j, Ab K O (K.add (p' (j + 1)) (K.neg (p (j + 1)))) (K.mul δ (K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ)))))
  (h0 : Ab K O (K.add (r' 0) (K.neg (r 0))) (K.mul δ (K.add K.one (K.neg κ))))

include k1 d0 hr hr' h h' c0 ck c0' ck' hp h0 in
/-- **the change of the pivots** -/
theorem pv : ∀ j, Ab K O (K.add (r' j) (K.neg (r j))) (K.mul δ (K.add K.one (K.neg κ)))
  | 0 => h0
  | j + 1 => by
    have w0 := to_sub K O _ _ k1
    have D0 := O.mul_nonneg _ _ d0 w0
    have q := cc1 K O (c j) (c' j) κ k1 (c0 j) (ck j) (c0' j) (ck' j)
    have a := ctr K O _ _ _ q.1 (pv j)
    have b := wid K O _ _ (K.mul κ (K.mul δ (K.add K.one (K.neg κ)))) a (of_cert K O _ _ _ (O.mul_nonneg _ _ D0 (to_sub K O _ _ q.2)) (by lib_ring))
    have e : K.add (r' (j + 1)) (K.neg (r (j + 1))) = K.add (K.add (p' (j + 1)) (K.neg (p (j + 1)))) (K.mul (K.mul (c j) (c' j)) (K.add (r' j) (K.neg (r j)))) := by
      rw [hr, hr']
      have d := dc K _ _ _ _ (h j) (h' j)
      have t : K.add (K.add (p' (j + 1)) (K.neg (c' j))) (K.neg (K.add (p (j + 1)) (K.neg (c j)))) =
          K.add (K.add (p' (j + 1)) (K.neg (p (j + 1)))) (K.neg (K.add (c' j) (K.neg (c j)))) := by lib_ring
      rw [t, d]
      lib_ring
    rw [e]
    have x := hp j
    exact ⟨of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ x.1) (to_sub K O _ _ b.1)) (by lib_ring),
      of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ x.2) (to_sub K O _ _ b.2)) (by lib_ring)⟩

include k1 d0 hr hr' h h' c0 ck c0' ck' hp h0 in
/-- **the change of the coefficients** -/
theorem cd (j : Nat) : O.le (K.mul (K.add (c' j) (K.neg (c j))) (K.add (c' j) (K.neg (c j)))) (K.mul (K.mul δ (K.add K.one (K.neg κ))) (K.mul δ (K.add K.one (K.neg κ)))) := by
  have a := pv K O p p' r r' c c' κ δ k1 d0 hr hr' h h' c0 ck c0' ck' hp h0 j
  have q := cc1 K O (c j) (c' j) κ k1 (c0 j) (ck j) (c0' j) (ck' j)
  have b := ab2 K O _ _ (wid K O _ _ (K.mul δ (K.add K.one (K.neg κ))) (ctr K O _ _ _ q.1 a) (of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ d0 (to_sub K O _ _ k1)) (to_sub K O _ _ (O.le_trans _ _ _ q.2 k1))) (by lib_ring)))
  rw [dc K _ _ _ _ (h j) (h' j)]
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) b
  lib_ring

include k1 d0 hr hr' h h' c0 ck c0' ck' hp h0 in
/-- **the change of the scales** -/
theorem sd (s : Nat → R) (s0 : ∀ j, O.le K.zero (s j)) (hs : ∀ j, K.mul (K.mul (s j) (s j)) (r' j) = r j) (j : Nat) :
    O.le (K.mul (K.add (s j) (K.neg K.one)) (K.add (s j) (K.neg K.one))) (K.mul (K.mul δ (K.add K.one (K.neg κ))) (K.mul δ (K.add K.one (K.neg κ)))) := by
  have a := pv K O p p' r r' c c' κ δ k1 d0 hr hr' h h' c0 ck c0' ck' hp h0 j
  have b := ab2 K O _ _ (wid K O _ _ (K.mul δ (K.add K.one (K.neg κ))) (ctr K O _ _ _ (c0' j) a) (of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ d0 (to_sub K O _ _ k1)) (to_sub K O _ _ (O.le_trans _ _ _ (ck' j) k1))) (by lib_ring)))
  have e : K.mul (c' j) (K.add (r' j) (K.neg (r j))) = K.neg (K.add (K.mul (s j) (s j)) (K.neg K.one)) := by
    rw [← hs j]
    have t : K.mul (c' j) (K.add (r' j) (K.neg (K.mul (K.mul (s j) (s j)) (r' j)))) = K.mul (K.mul (c' j) (r' j)) (K.add K.one (K.neg (K.mul (s j) (s j)))) := by lib_ring
    rw [t, h' j]
    lib_ring
  rw [e] at b
  refine O.le_trans _ _ _ ?_ b
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (K.add (s j) (K.neg K.one))) (nn_add K O _ _ (nn_add K O _ _ (s0 j) (s0 j)) (TwistGap.sq0 K O (s j)))) (by lib_ring)
end

/-- **the relative change** -/
theorem rl (δ w i : R) (hi : K.mul i w = K.one) : K.mul (K.mul (K.mul δ w) (K.mul δ w)) (K.mul i i) = K.mul δ δ := by
  have e : K.mul (K.mul (K.mul δ w) (K.mul δ w)) (K.mul i i) = K.mul (K.mul (K.mul i w) (K.mul i w)) (K.mul δ δ) := by lib_ring
  rw [e, hi]
  lib_ring

theorem fin (δ w i : R) (hi : K.mul i w = K.one) :
    K.add (K.mul (K.mul δ w) (K.mul δ w)) (K.mul (tw K) (K.add (K.mul (K.mul (K.mul δ w) (K.mul δ w)) (K.mul i i)) (K.mul (K.mul δ w) (K.mul δ w)))) =
      K.add (K.mul (K.mul δ w) (K.mul δ w)) (K.mul (tw K) (K.add (K.mul δ δ) (K.mul (K.mul δ w) (K.mul δ w)))) := by
  rw [rl K δ w i hi]

end TwPivs
#print axioms TwPivs.ab2
#print axioms TwPivs.ctr
#print axioms TwPivs.wid
#print axioms TwPivs.cc1
#print axioms TwPivs.dc
#print axioms TwPivs.pv
#print axioms TwPivs.cd
#print axioms TwPivs.sd
#print axioms TwPivs.rl
#print axioms TwPivs.fin
