/-
  ym/VFour — T45, G56e-4b5f (b): the four-point inequality behind C + E ≥ 0 for the v side.
    geo    1 − Z^n = (1 − Z)·G(n),  G(n) = Σ_{i<n} Z^i
    key    N·(1 − Z^d)·Z^N ≤ d·(1 − Z^N)            (0 ≤ Z ≤ 1)
    four   Z^N·(d + (1 − Z^d)(A + N)) ≤ d + (1 − Z^d)·A   (0 ≤ A)
  With Z = y², A = j(j+d+1), N = t(2j+t+d+1) (so A + N = (j+t)(j+t+d+1)) this is the mirror-pair
  bound w_e ≥ 0 of the window ratio comparison.  Lean 4 core only, no axioms.
-/
import ym.AltSum
import ym.ConeBound
import ym.NegBin
import ym.BinAlt
import ym.BDom
import ym.N0Close
import ym.RingZ

namespace VFour

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem le_of_sub (a b : R) (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl a)
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))

/-- Geometric partial sum Σ_{i<n} Z^i. -/
def G (Z : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (G Z n) (pwR K Z n)

theorem geo (Z : R) : ∀ n, K.add K.one (K.neg (pwR K Z n)) = K.mul (K.add K.one (K.neg Z)) (G K Z n)
  | 0 => by
    show K.add K.one (K.neg K.one) = K.mul (K.add K.one (K.neg Z)) K.zero
    lib_ring
  | n + 1 => by
    show K.add K.one (K.neg (K.mul (pwR K Z n) Z)) = K.mul (K.add K.one (K.neg Z)) (K.add (G K Z n) (pwR K Z n))
    rw [K.distrib, ← geo Z n]
    lib_ring

theorem G_le (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) :
    ∀ n, O.le (G K Z n) (cN K n)
  | 0 => by show O.le K.zero (cN K 0); exact BDom.cnn K O h1 0
  | n + 1 => by
    have s := O.add_le_add _ _ _ _ (G_le h1 Z hZ0 hZ1 n) (ConeBound.pw_anti K O h1 Z hZ0 hZ1 n 0 (Nat.zero_le n))
    rw [BinAlt.cN_succ]; exact s

theorem G_ge (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) :
    ∀ n, O.le (K.mul (cN K n) (pwR K Z n)) (G K Z n)
  | 0 => by
    show O.le (K.mul (cN K 0) K.one) K.zero
    exact N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z)
  | n + 1 => by
    show O.le (K.mul (cN K (n + 1)) (K.mul (pwR K Z n) Z)) (K.add (G K Z n) (pwR K Z n))
    rw [BinAlt.cN_succ]
    have X0 : O.le K.zero (K.mul (cN K n) (pwR K Z n)) :=
      O.mul_nonneg _ _ (BDom.cnn K O h1 n) (NegBin.pw_nn K O Z hZ0 h1 n)
    have a := O.mul_le_mul_right _ _ _ hZ1 X0
    have b := O.mul_le_mul_right _ _ _ hZ1 (NegBin.pw_nn K O Z hZ0 h1 n)
    have s := O.add_le_add _ _ _ _ a b
    have t := O.add_le_add _ _ _ _ (G_ge h1 Z hZ0 hZ1 n) (O.le_refl (pwR K Z n))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) t))
    · lib_ring
    · lib_ring

theorem key (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (d N : Nat) :
    O.le (K.mul (cN K N) (K.mul (K.add K.one (K.neg (pwR K Z d))) (pwR K Z N)))
      (K.mul (cN K d) (K.add K.one (K.neg (pwR K Z N)))) := by
  rw [geo K Z d, geo K Z N]
  have nz : O.le K.zero (K.mul (cN K N) (pwR K Z N)) :=
    O.mul_nonneg _ _ (BDom.cnn K O h1 N) (NegBin.pw_nn K O Z hZ0 h1 N)
  have c1 := O.mul_le_mul_right _ _ _ (G_le K O h1 Z hZ0 hZ1 d) nz
  have c2 := O.mul_le_mul_right _ _ _ (G_ge K O h1 Z hZ0 hZ1 N) (BDom.cnn K O h1 d)
  have c3 := O.le_trans _ _ _ c1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) c2)
  have c4 := O.mul_le_mul_right _ _ _ c3 (AltSum.le_sub K O K.one Z hZ1)
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ c4 (N0Close.le_eq K O _ _ (by lib_ring)))

theorem four (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (d N : Nat)
    (A : R) (hA : O.le K.zero A) :
    O.le (K.mul (pwR K Z N) (K.add (cN K d) (K.mul (K.add K.one (K.neg (pwR K Z d))) (K.add A (cN K N)))))
      (K.add (cN K d) (K.mul (K.add K.one (K.neg (pwR K Z d))) A)) := by
  have k := AltSum.le_sub K O _ _ (key K O h1 Z hZ0 hZ1 d N)
  have ud := AltSum.le_sub K O K.one _ (ConeBound.pw_anti K O h1 Z hZ0 hZ1 d 0 (Nat.zero_le d))
  have uN := AltSum.le_sub K O K.one _ (ConeBound.pw_anti K O h1 Z hZ0 hZ1 N 0 (Nat.zero_le N))
  have p := O.mul_nonneg _ _ (O.mul_nonneg _ _ ud hA) uN
  have s := O.add_le_add _ _ _ _ k p
  refine le_of_sub K O _ _ (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_)))
  · lib_ring
  · lib_ring

end VFour

#print axioms VFour.le_of_sub
#print axioms VFour.geo
#print axioms VFour.G_le
#print axioms VFour.G_ge
#print axioms VFour.key
#print axioms VFour.four
