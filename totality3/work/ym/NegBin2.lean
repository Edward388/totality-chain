/-
  ym/NegBin2 — T45, G56e-4b5 [T1] (R2a): the index-shift identity for b(k, i) = C(i + k, k) (NegBin.b),
      shift   (k + 1)·b(k+1, i) = (k + 1 + i)·b(k, i)
      ib_le   i·b(k, i) ≤ (k + 1)·b(k+1, i)
  (via the companion (i + 1)·b(k, i+1) = (k + 1 + i)·b(k, i), both by induction), so a monomial i^j·b(k, i)
  is bounded by (k+1)⋯(k+j)·b(k+j, i) and NegBin.bound applies.  Lean 4 core only, no axioms.
-/
import ym.NegBin

namespace NegBin2

open YMChain LinkIntegral SU2Char QBinom NegBin

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem shift_of (k : Nat)
    (hN : ∀ i, K.mul (cN K (i + 1)) (b K k (i + 1)) = K.mul (cN K (k + 1 + i)) (b K k i)) :
    ∀ i, K.mul (cN K (k + 1)) (b K (k + 1) i) = K.mul (cN K (k + 1 + i)) (b K k i)
  | 0 => by
    show K.mul (cN K (k + 1)) (K.add K.zero (b K k 0)) = K.mul (cN K (k + 1)) (b K k 0)
    lib_ring
  | i + 1 => by
    have e1 := shift_of k hN i
    have e2 : K.mul (K.add K.one (cN K i)) (b K k (i + 1)) = K.mul (cN K (k + 1 + i)) (b K k i) := hN i
    show K.mul (cN K (k + 1)) (K.add (b K (k + 1) i) (b K k (i + 1)))
      = K.mul (K.add K.one (cN K (k + 1 + i))) (b K k (i + 1))
    rw [cN_add K (k + 1) i] at e1 e2 ⊢
    generalize cN K (k + 1) = c at e1 e2 ⊢
    generalize cN K i = d at e1 e2 ⊢
    generalize b K (k + 1) i = B1 at e1 e2 ⊢
    generalize b K k i = B0 at e1 e2 ⊢
    generalize b K k (i + 1) = B2 at e1 e2 ⊢
    have e : K.mul c (K.add B1 B2) = K.add (K.mul c B1) (K.mul c B2) := by lib_ring
    rw [e, e1, ← e2]
    lib_ring

theorem comp : ∀ k i, K.mul (cN K (i + 1)) (b K k (i + 1)) = K.mul (cN K (k + 1 + i)) (b K k i)
  | 0, i => by
    rw [cN_add K (0 + 1) i]
    show K.mul (K.add K.one (cN K i)) K.one = K.mul (K.add (K.add K.one K.zero) (cN K i)) K.one
    lib_ring
  | k + 1, i => by
    have e2 : K.mul (K.add K.one (cN K i)) (b K k (i + 1)) = K.mul (cN K (k + 1 + i)) (b K k i) := comp k i
    have e1 := shift_of K k (comp k) i
    show K.mul (K.add K.one (cN K i)) (K.add (b K (k + 1) i) (b K k (i + 1)))
      = K.mul (cN K (k + 1 + 1 + i)) (b K (k + 1) i)
    rw [cN_add K (k + 1 + 1) i]
    rw [cN_add K (k + 1) i] at e1 e2
    show _ = K.mul (K.add (K.add K.one (cN K (k + 1))) (cN K i)) (b K (k + 1) i)
    generalize cN K (k + 1) = c at e1 e2 ⊢
    generalize cN K i = d at e1 e2 ⊢
    generalize b K (k + 1) i = B1 at e1 e2 ⊢
    generalize b K k i = B0 at e1 e2 ⊢
    generalize b K k (i + 1) = B2 at e1 e2 ⊢
    have e : K.mul (K.add K.one d) (K.add B1 B2) = K.add (K.mul (K.add K.one d) B1) (K.mul (K.add K.one d) B2) := by
      lib_ring
    rw [e, e2, ← e1]
    lib_ring

theorem shift (k i : Nat) : K.mul (cN K (k + 1)) (b K (k + 1) i) = K.mul (cN K (k + 1 + i)) (b K k i) :=
  shift_of K k (comp K k) i

theorem ib_le (h1 : O.le K.zero K.one) (k i : Nat) :
    O.le (K.mul (cN K i) (b K k i)) (K.mul (cN K (k + 1)) (b K (k + 1) i)) := by
  rw [shift K k i, cN_add K (k + 1) i]
  have hp := O.mul_nonneg _ _ (BDom.cnn K O h1 (k + 1)) (NegBin.b_nn K O h1 k i)
  have := O.add_le_add _ _ _ _ hp (O.le_refl (K.mul (cN K i) (b K k i)))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_))
  · lib_ring
  · generalize cN K (k + 1) = c
    generalize cN K i = d
    lib_ring

end NegBin2

#print axioms NegBin2.shift_of
#print axioms NegBin2.comp
#print axioms NegBin2.shift
#print axioms NegBin2.ib_le
