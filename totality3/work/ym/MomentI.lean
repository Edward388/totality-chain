/-
  ym/MomentI — T45, G56e-4b5 [T1] (R2a-2): power moments of a geometric weight,
      pow_le_b   i^a ≤ a!·b(a, i)                                   (b = NegBin.b, b(a,i) = C(i+a, a))
      moment     0 ≤ w ≤ 1  ⇒  (1 − w)^{a+1}·Σ_{i<n} w^i·i^a ≤ a!
  Lean 4 core only, no axioms.
-/
import ym.NegBin2
import ym.PolyMono

namespace MomentI

open YMChain LinkIntegral SU2Char QBinom NegBin

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a! -/
def fct : Nat → Nat
  | 0 => 1
  | a + 1 => fct a * (a + 1)

theorem pow_le_b (h1 : O.le K.zero K.one) : ∀ a i, O.le (pwR K (cN K i) a) (K.mul (cN K (fct a)) (b K a i))
  | 0, i => by
    show O.le K.one (K.mul (cN K 1) K.one)
    exact N0Close.le_eq K O _ _ (by unfold SU2Char.cN; show _ = K.mul (K.add K.one K.zero) K.one; lib_ring)
  | a + 1, i => by
    have ih := pow_le_b h1 a i
    have hi := BDom.cnn K O h1 i
    have t1 := O.mul_le_mul_right _ _ _ ih hi
    have t2 := PolyMono.mul_le_left K O (cN K (fct a)) _ _ (BDom.cnn K O h1 (fct a)) (NegBin2.ib_le K O h1 a i)
    show O.le (K.mul (pwR K (cN K i) a) (cN K i)) (K.mul (cN K (fct a * (a + 1))) (b K (a + 1) i))
    rw [SU2CharExp.cN_mul K (fct a) (a + 1)]
    refine O.le_trans _ _ _ t1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t2 (N0Close.le_eq K O _ _ ?_)))
    · generalize cN K (fct a) = c
      generalize b K a i = B
      generalize cN K i = d
      lib_ring
    · generalize cN K (fct a) = c
      generalize b K (a + 1) i = B
      generalize cN K (a + 1) = d
      lib_ring

theorem sum_le (f g : Nat → R) (h : ∀ i, O.le (f i) (g i)) : ∀ n, O.le (sumN K f n) (sumN K g n)
  | 0 => O.le_refl _
  | n + 1 => O.add_le_add _ _ _ _ (sum_le f g h n) (h n)

theorem moment (h1 : O.le K.zero K.one) (w : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (a n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg w)) (a + 1)) (sumN K (fun i => K.mul (pwR K w i) (pwR K (cN K i) a)) n))
      (cN K (fct a)) := by
  have hs := sum_le K O (fun i => K.mul (pwR K w i) (pwR K (cN K i) a))
    (fun i => K.mul (cN K (fct a)) (K.mul (b K a i) (pwR K w i)))
    (fun i => by
      have t := PolyMono.mul_le_left K O (pwR K w i) _ _ (NegBin.pw_nn K O w hw0 h1 i) (pow_le_b K O h1 a i)
      exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by
        generalize pwR K w i = P
        generalize cN K (fct a) = c
        generalize b K a i = B
        lib_ring))) n
  have e : sumN K (fun i => K.mul (cN K (fct a)) (K.mul (b K a i) (pwR K w i))) n = K.mul (cN K (fct a)) (F K w a n) := by
    unfold F
    exact sumN_mul K (cN K (fct a)) (fun i => K.mul (b K a i) (pwR K w i)) n
  rw [e] at hs
  have hu := NegBin.pw_nn K O _ (BDom.subNN K O _ _ hw1) h1 (a + 1)
  have t := PolyMono.mul_le_left K O _ _ _ hu hs
  have bd := NegBin.bound K O h1 w hw0 hw1 a n
  have t2 := PolyMono.mul_le_left K O (cN K (fct a)) _ _ (BDom.cnn K O h1 (fct a)) bd
  refine O.le_trans _ _ _ t (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t2 (N0Close.le_eq K O _ _ ?_)))
  · generalize pwR K (K.add K.one (K.neg w)) (a + 1) = U
    generalize F K w a n = Fv
    generalize cN K (fct a) = c
    lib_ring
  · lib_ring

end MomentI

#print axioms MomentI.pow_le_b
#print axioms MomentI.sum_le
#print axioms MomentI.moment
