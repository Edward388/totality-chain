/-
  ym/GapTwo — T45, CL1-b3, step 4b, route 3: the gap of ym/TwistGap with the best constant.
    cen2     **|a×b|² |c|² ≤ 2 (|a×c|² + |b×c|²)** for |a|, |b| ≤ 1 (the constant in ym/TwistGap is 3)
    gap2     **(1 + τ(a,b)) + (1 + τ(c,d)) + Σ (1 − τ) ≥ 2** for unit quaternions, the sum over the pairs (a,c), (a,d), (b,c), (b,d)
    sharp    for a = b = 1, c = i, d = j the left side is equal to 2
  Lean 4 core only, no axioms.
-/
import ym.TwistGap

namespace GapTwo

open YMChain QBinom UVRec TwistGap

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the triple product, written with b -/
theorem trip' (a b c : V3 R) : K.mul (dot K (cr K a b) c) (dot K (cr K a b) c) = K.mul (dot K b (cr K a c)) (dot K b (cr K a c)) := by
  have e : dot K (cr K a b) c = K.neg (dot K b (cr K a c)) := by
    dsimp only [dot, cr]
    lib_ring
  rw [e]
  lib_ring

/-- **nearly commuting with a and b, c is nearly central, with the constant 2** -/
theorem cen2 (a b c : V3 R) (ha : O.le (nr K a) K.one) (hb : O.le (nr K b) K.one) :
    O.le (K.mul (nr K (cr K a b)) (nr K c)) (dbl K (K.add (nr K (cr K a c)) (nr K (cr K b c)))) := by
  have t1 := trip' K a b c
  have t2 : K.mul (dot K (cr K a b) c) (dot K (cr K a b) c) = K.mul (dot K a (cr K b c)) (dot K a (cr K b c)) := by rw [trip]
  have l1 := lagr K a (cr K b c)
  have l2 := lagr K b (cr K a c)
  have d1 := to_sub K O _ _ (drop K O _ _ ha (nr0 K O (cr K b c)))
  have d2 := to_sub K O _ _ (drop K O _ _ hb (nr0 K O (cr K a c)))
  have p := para K (cr K a (cr K b c)) (cr K b (cr K a c))
  rw [← jac] at p
  have h4 := nr0 K O (ad K (cr K a (cr K b c)) (cr K b (cr K a c)))
  have q0 := sq0 K O (dot K (cr K a b) c)
  rw [← t2] at l1
  rw [← t1] at l2
  rw [lagr K (cr K a b) c]
  generalize nr K (cr K (cr K a b) c) = n at p ⊢
  generalize nr K (ad K (cr K a (cr K b c)) (cr K b (cr K a c))) = m at p h4
  generalize nr K (cr K a (cr K b c)) = s at p l1
  generalize nr K (cr K b (cr K a c)) = t at p l2
  generalize K.mul (dot K (cr K a b) c) (dot K (cr K a b) c) = q at l1 l2 q0 ⊢
  rw [l1] at d1
  rw [l2] at d2
  generalize nr K (cr K a c) = x at d2 ⊢
  generalize nr K (cr K b c) = y at d1 ⊢
  have e : n = K.add (K.add (K.add s s) (K.add t t)) (K.neg m) := by
    rw [← p]
    lib_ring
  rw [e]
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ d1 d1) (nn_add K O _ _ d2 d2)) (nn_add K O _ _ (nn_add K O _ _ q0 (nn_add K O _ _ q0 q0)) h4)) ?_
  unfold dbl
  lib_ring

/-- the six defects -/
def six (a b c d : H4 R) : R :=
  K.add (K.add (K.add K.one (tau K a b)) (K.add K.one (tau K c d)))
    (K.add (K.add (K.add K.one (K.neg (tau K a c))) (K.add K.one (K.neg (tau K b c)))) (K.add (K.add K.one (K.neg (tau K a d))) (K.add K.one (K.neg (tau K b d)))))

/-- **the gap with the best constant** -/
theorem gap2 (a b c d : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) (hc : qn K c = K.one) (hd : qn K d = K.one) :
    O.le (dbl K K.one) (six K a b c d) := by
  unfold six
  have va := vec_le K O a ha
  have vb := vec_le K O b hb
  have vc := vec_le K O c hc
  have vd := vec_le K O d hd
  have qa : O.le (nr K (cr K c.v d.v)) (nr K c.v) := O.le_trans _ _ _ (cr_le K O _ _) (by
    rw [K.mul_comm]
    exact drop K O _ _ vd (nr0 K O _))
  have qb : O.le (nr K (cr K c.v d.v)) (nr K d.v) := O.le_trans _ _ _ (cr_le K O _ _) (drop K O _ _ vc (nr0 K O _))
  have pl : O.le (nr K (cr K a.v b.v)) K.one := O.le_trans _ _ _ (cr_le K O _ _) (O.le_trans _ _ _ (drop K O _ _ va (nr0 K O _)) vb)
  have ql : O.le (nr K (cr K c.v d.v)) K.one := O.le_trans _ _ _ qa vc
  have m1 := cen2 K O a.v b.v c.v va vb
  have m2 := cen2 K O a.v b.v d.v va vb
  have p0 := nr0 K O (cr K a.v b.v)
  have n1 := O.mul_nonneg _ _ p0 (to_sub K O _ _ qa)
  have n2 := O.mul_nonneg _ _ p0 (to_sub K O _ _ qb)
  have n3 := O.mul_nonneg _ _ (to_sub K O _ _ pl) (to_sub K O _ _ ql)
  rw [com_re, com_re, com_re, com_re, com_re, com_re, ha, hb, hc, hd]
  generalize nr K (cr K a.v b.v) = P at *
  generalize nr K (cr K c.v d.v) = Q at *
  generalize nr K (cr K a.v c.v) = x1 at *
  generalize nr K (cr K b.v c.v) = x2 at *
  generalize nr K (cr K a.v d.v) = x3 at *
  generalize nr K (cr K b.v d.v) = x4 at *
  generalize nr K c.v = C at *
  generalize nr K d.v = D at *
  have s1 := nn_add K O _ _ (to_sub K O _ _ m1) n1
  have s2 := nn_add K O _ _ (to_sub K O _ _ m2) n2
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ s1 s2) (nn_add K O _ _ n3 n3)) ?_
  unfold dbl
  lib_ring

/-- the four quaternions 1, 1, i, j -/
theorem sharp : six K ⟨K.one, ⟨K.zero, K.zero, K.zero⟩⟩ ⟨K.one, ⟨K.zero, K.zero, K.zero⟩⟩ ⟨K.zero, ⟨K.one, K.zero, K.zero⟩⟩ ⟨K.zero, ⟨K.zero, K.one, K.zero⟩⟩ = dbl K K.one := by
  unfold six
  rw [com_re, com_re, com_re, com_re]
  dsimp only [qn, nr, dot, cr, dbl]
  lib_ring

end GapTwo

#print axioms GapTwo.cen2
#print axioms GapTwo.gap2
#print axioms GapTwo.sharp
