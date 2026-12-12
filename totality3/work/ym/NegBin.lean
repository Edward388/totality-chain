/-
  ym/NegBin — T45, G56e-4b5 [T1] (R2a): negative-binomial moment bounds for the Boole remainder.
  With b(0, i) = 1, b(k+1, i) = Σ_{j ≤ i} b(k, j)  (= C(i+k, k)) and F_k(n) = Σ_{i<n} b(k, i) w^i:
      geo     (1 − w)·F_0(n) + w^n = 1
      step    F_k(n) = (1 − w)·F_{k+1}(n) + w^n·Σ_{i<n} b(k, i)
      bound   0 ≤ w ≤ 1  ⇒  (1 − w)^{k+1}·F_k(n) ≤ 1
  Lean 4 core only, no axioms.
-/
import ym.BernSub

namespace NegBin

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- b(k, i) = C(i + k, k), by the hockey-stick recursion -/
def b : Nat → Nat → R
  | 0, _ => K.one
  | k + 1, i => sumN K (b k) (i + 1)

/-- F_k(n) = Σ_{i<n} b(k, i) w^i -/
def F (w : R) (k n : Nat) : R := sumN K (fun i => K.mul (b K k i) (pwR K w i)) n

theorem sum_nn (f : Nat → R) (h1 : O.le K.zero K.one) (h : ∀ j, O.le K.zero (f j)) : ∀ n, O.le K.zero (sumN K f n)
  | 0 => O.le_refl _
  | n + 1 => by
    have := O.add_le_add _ _ _ _ (sum_nn f h1 h n) (h n)
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) this

theorem b_nn (h1 : O.le K.zero K.one) : ∀ k i, O.le K.zero (b K k i)
  | 0, _ => h1
  | k + 1, i => sum_nn K O (b K k) h1 (b_nn h1 k) (i + 1)

theorem pw_nn (w : R) (hw : O.le K.zero w) (h1 : O.le K.zero K.one) : ∀ s, O.le K.zero (pwR K w s)
  | 0 => h1
  | s + 1 => O.mul_nonneg _ _ (pw_nn w hw h1 s) hw

theorem geo (w : R) : ∀ n,
    K.add (K.mul (K.add K.one (K.neg w)) (F K w 0 n)) (pwR K w n) = K.one
  | 0 => by
    show K.add (K.mul (K.add K.one (K.neg w)) K.zero) K.one = K.one
    lib_ring
  | n + 1 => by
    have ih := geo w n
    show K.add (K.mul (K.add K.one (K.neg w)) (K.add (F K w 0 n) (K.mul K.one (pwR K w n))))
      (K.mul (pwR K w n) w) = K.one
    refine Eq.trans ?_ ih
    generalize F K w 0 n = A
    generalize pwR K w n = P
    lib_ring

theorem step (w : R) (k : Nat) : ∀ n,
    F K w k n = K.add (K.mul (K.add K.one (K.neg w)) (F K w (k + 1) n)) (K.mul (pwR K w n) (sumN K (b K k) n))
  | 0 => by
    show K.zero = K.add (K.mul (K.add K.one (K.neg w)) K.zero) (K.mul K.one K.zero)
    lib_ring
  | n + 1 => by
    have ih := step w k n
    show K.add (F K w k n) (K.mul (b K k n) (pwR K w n))
      = K.add (K.mul (K.add K.one (K.neg w))
          (K.add (F K w (k + 1) n) (K.mul (K.add (sumN K (b K k) n) (b K k n)) (pwR K w n))))
        (K.mul (K.mul (pwR K w n) w) (K.add (sumN K (b K k) n) (b K k n)))
    rw [ih]
    generalize F K w (k + 1) n = A
    generalize pwR K w n = P
    generalize sumN K (b K k) n = E
    generalize b K k n = c
    lib_ring

theorem mono (h1 : O.le K.zero K.one) (w : R) (hw : O.le K.zero w) (k n : Nat) :
    O.le (K.mul (K.add K.one (K.neg w)) (F K w (k + 1) n)) (F K w k n) := by
  have hPE := O.mul_nonneg _ _ (pw_nn K O w hw h1 n) (sum_nn K O (b K k) h1 (b_nn K O h1 k) n)
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add K.one (K.neg w)) (F K w (k + 1) n))) hPE
  rw [step K w k n]
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) this

theorem bound (h1 : O.le K.zero K.one) (w : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) : ∀ k n,
    O.le (K.mul (pwR K (K.add K.one (K.neg w)) (k + 1)) (F K w k n)) K.one
  | 0, n => by
    have hP := pw_nn K O w hw0 h1 n
    have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add K.one (K.neg w)) (F K w 0 n))) hP
    rw [geo K w n] at this
    show O.le (K.mul (K.mul K.one (K.add K.one (K.neg w))) (F K w 0 n)) K.one
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) this
  | k + 1, n => by
    have ih := bound h1 w hw0 hw1 k n
    have hu := pw_nn K O _ (BDom.subNN K O _ _ hw1) h1 (k + 1)
    have hm := O.mul_le_mul_right _ _ _ (mono K O h1 w hw0 k n) hu
    have e : K.mul (pwR K (K.add K.one (K.neg w)) (k + 1 + 1)) (F K w (k + 1) n)
        = K.mul (K.mul (K.add K.one (K.neg w)) (F K w (k + 1) n)) (pwR K (K.add K.one (K.neg w)) (k + 1)) := by
      show K.mul (K.mul (pwR K (K.add K.one (K.neg w)) (k + 1)) (K.add K.one (K.neg w))) (F K w (k + 1) n) = _
      lib_ring
    rw [e]
    refine O.le_trans _ _ _ hm (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) ih)
    lib_ring

end NegBin

#print axioms NegBin.sum_nn
#print axioms NegBin.b_nn
#print axioms NegBin.pw_nn
#print axioms NegBin.geo
#print axioms NegBin.step
#print axioms NegBin.mono
#print axioms NegBin.bound
