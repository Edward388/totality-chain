/-
  ym/CombineGap — T45C-g1 step 46 (from the truncated model to the Wilson weight): an ordered-ring estimate that moves
  a clustering bound from one family of integrals Z to a nearby family W.  If |Z_F| ≤ A and |W_F − Z_F| ≤ T for the
  four observables F ∈ {U_pU_q, 1, U_p, U_q}, then
      |W_pq W_1 − W_p W_q| ≤ |Z_pq Z_1 − Z_p Z_q| + 4AT + 2T².
  Used with Z = the truncated-weight sums of ym/GapWilson and W = the Wilson integrals Z_N(F) of stmt/clay/WilsonG
  (ym/GapWilson.ident gives T).
    abs_eq     rewriting both sides of an absolute-value bound
    abs_neg    |x| ≤ e ⇒ |−x| ≤ e
    abs_near   |Z| ≤ A, |W − Z| ≤ T ⇒ |W| ≤ A + T
    diff_bd    the error term alone
    comb       the four-term estimate above
    comb2      the doubled form (the form of ym/TruncGap.gap_trunc)
    sq_le      |Z| ≤ A ⇒ Z² ≤ A²
-/
import ym.TMZ

namespace CombineGap

open YMChain TMZ

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem abs_eq (e e' x x' : R) (he : e = e') (hx : x = x') (h : AbsLe K O e x) : AbsLe K O e' x' := by
  rw [← he, ← hx]; exact h

theorem abs_neg (e x : R) (h : AbsLe K O e x) : AbsLe K O e (K.neg x) :=
  ⟨nn_eq K O _ _ (by lib_ring) h.2, nn_eq K O _ _ (by lib_ring) h.1⟩

theorem abs_near (A T Z W : R) (hZ : AbsLe K O A Z) (hW : AbsLe K O T (K.add W (K.neg Z))) :
    AbsLe K O (K.add A T) W :=
  abs_eq K O _ _ _ _ rfl (by lib_ring) (abs_add K O A T Z (K.add W (K.neg Z)) hZ hW)

/-- the error of the connected two-point function under a uniform approximation -/
theorem diff_bd (A T Z1 Zp Zq Zpq W1 Wp Wq Wpq : R) (hA : O.le K.zero A) (hT : O.le K.zero T)
    (z1 : AbsLe K O A Z1) (zp : AbsLe K O A Zp) (zq : AbsLe K O A Zq) (zpq : AbsLe K O A Zpq)
    (d1 : AbsLe K O T (K.add W1 (K.neg Z1))) (dp : AbsLe K O T (K.add Wp (K.neg Zp)))
    (dq : AbsLe K O T (K.add Wq (K.neg Zq))) (dpq : AbsLe K O T (K.add Wpq (K.neg Zpq))) :
    AbsLe K O (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul A T))
        (K.mul (K.add K.one K.one) (K.mul T T)))
      (K.add (K.add (K.mul Wpq W1) (K.neg (K.mul Wp Wq))) (K.neg (K.add (K.mul Zpq Z1) (K.neg (K.mul Zp Zq))))) := by
  have hAT : O.le K.zero (K.add A T) := nn_add K O _ _ hA hT
  have w1 := abs_near K O A T Z1 W1 z1 d1
  have wq := abs_near K O A T Zq Wq zq dq
  have t1 := abs_mul K O T (K.add A T) _ _ dpq w1 hAT
  have t2 := abs_mul K O A T _ _ zpq d1 hT
  have t3 := abs_neg K O _ _ (abs_mul K O T (K.add A T) _ _ dp wq hAT)
  have t4 := abs_neg K O _ _ (abs_mul K O A T _ _ zp dq hT)
  have s := abs_add K O _ _ _ _ (abs_add K O _ _ _ _ (abs_add K O _ _ _ _ t1 t2) t3) t4
  exact abs_eq K O _ _ _ _ (by lib_ring) (by lib_ring) s

/-- **moving a connected two-point bound along a uniform approximation** -/
theorem comb (A T E Z1 Zp Zq Zpq W1 Wp Wq Wpq : R) (hA : O.le K.zero A) (hT : O.le K.zero T)
    (z1 : AbsLe K O A Z1) (zp : AbsLe K O A Zp) (zq : AbsLe K O A Zq) (zpq : AbsLe K O A Zpq)
    (d1 : AbsLe K O T (K.add W1 (K.neg Z1))) (dp : AbsLe K O T (K.add Wp (K.neg Zp)))
    (dq : AbsLe K O T (K.add Wq (K.neg Zq))) (dpq : AbsLe K O T (K.add Wpq (K.neg Zpq)))
    (hD : AbsLe K O E (K.add (K.mul Zpq Z1) (K.neg (K.mul Zp Zq)))) :
    AbsLe K O (K.add E (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul A T))
        (K.mul (K.add K.one K.one) (K.mul T T))))
      (K.add (K.mul Wpq W1) (K.neg (K.mul Wp Wq))) :=
  abs_eq K O _ _ _ _ rfl (by lib_ring)
    (abs_add K O _ _ _ _ hD (diff_bd K O A T Z1 Zp Zq Zpq W1 Wp Wq Wpq hA hT z1 zp zq zpq d1 dp dq dpq))

/-- the doubled form (as produced by ym/TruncGap.gap_trunc) -/
theorem comb2 (A T E Z1 Zp Zq Zpq W1 Wp Wq Wpq : R) (hA : O.le K.zero A) (hT : O.le K.zero T)
    (z1 : AbsLe K O A Z1) (zp : AbsLe K O A Zp) (zq : AbsLe K O A Zq) (zpq : AbsLe K O A Zpq)
    (d1 : AbsLe K O T (K.add W1 (K.neg Z1))) (dp : AbsLe K O T (K.add Wp (K.neg Zp)))
    (dq : AbsLe K O T (K.add Wq (K.neg Zq))) (dpq : AbsLe K O T (K.add Wpq (K.neg Zpq)))
    (hD : AbsLe K O E (K.add (K.add (K.mul Zpq Z1) (K.neg (K.mul Zp Zq))) (K.add (K.mul Zpq Z1) (K.neg (K.mul Zp Zq))))) :
    AbsLe K O (K.add E (K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul A T)) (K.mul (K.add K.one K.one) (K.mul T T)))
        (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul A T)) (K.mul (K.add K.one K.one) (K.mul T T)))))
      (K.add (K.add (K.mul Wpq W1) (K.neg (K.mul Wp Wq))) (K.add (K.mul Wpq W1) (K.neg (K.mul Wp Wq)))) := by
  have d := diff_bd K O A T Z1 Zp Zq Zpq W1 Wp Wq Wpq hA hT z1 zp zq zpq d1 dp dq dpq
  exact abs_eq K O _ _ _ _ rfl (by lib_ring) (abs_add K O _ _ _ _ hD (abs_add K O _ _ _ _ d d))

/-- the normalisation: |Z_1| ≤ A gives Z_1² ≤ A² -/
theorem sq_le (A Z : R) (hA : O.le K.zero A) (h : AbsLe K O A Z) : AbsLe K O (K.mul A A) (K.mul Z Z) :=
  abs_mul K O A A Z Z h h hA

end CombineGap

#print axioms CombineGap.abs_eq
#print axioms CombineGap.abs_neg
#print axioms CombineGap.abs_near
#print axioms CombineGap.diff_bd
#print axioms CombineGap.comb
#print axioms CombineGap.comb2
#print axioms CombineGap.sq_le
