/-
  ym/BinAlt — T45, G56e-4b5 [T1] (R2a): alternating binomial truncations of (1 − x)^N (0 ≤ x ≤ 1), used to pin
  ρ = w·q^{2m} between polynomial bounds:
      low5   T₅(N, −x) ≤ 120·(1 − x)^N,     T₅(n, a) = Σ_{k ≤ 5} (120/k!)·n(n−1)⋯(n−k+1)·a^k
      up6    720·(1 − x)^N ≤ T₆(N, −x)       (BinLow.T6)
  from T₅(n+1, a) + n⋯(n−4)·a⁶ = (1 + a)·T₅(n, a) and BinLow.step at a = −x.  Lean 4 core only, no axioms.
-/
import ym.BinLow

namespace BinAlt

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- T₅(n, a) (scaled by 5! = 120) -/
def T5 (n a : R) : R :=
  (K.add (K.add (K.add (K.add (K.add (K.mul (cN K 120) (K.mul K.one K.one)) (K.mul (cN K 120) (K.mul (K.add n (K.neg (cN K 0))) a))) (K.mul (cN K 60) (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.mul a a)))) (K.mul (cN K 20) (K.mul (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.add n (K.neg (cN K 2)))) (K.mul (K.mul a a) a)))) (K.mul (cN K 5) (K.mul (K.mul (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.add n (K.neg (cN K 2)))) (K.add n (K.neg (cN K 3)))) (K.mul (K.mul (K.mul a a) a) a)))) (K.mul (cN K 1) (K.mul (K.mul (K.mul (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.add n (K.neg (cN K 2)))) (K.add n (K.neg (cN K 3)))) (K.add n (K.neg (cN K 4)))) (K.mul (K.mul (K.mul (K.mul a a) a) a) a))))

/-- n(n−1)⋯(n−4) -/
def ff5 (n : R) : R := (K.mul (K.mul (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.add n (K.neg (cN K 2)))) (K.add n (K.neg (cN K 3)))) (K.add n (K.neg (cN K 4))))

theorem step5 (n a : R) : K.add (T5 K (K.add n K.one) a) (K.mul (ff5 K n) (K.mul (K.mul (K.mul (K.mul (K.mul a a) a) a) a) a)) = K.mul (T5 K n a) (K.add K.one a) := by
  unfold T5 ff5
  unfold SU2Char.cN
  ring_z

theorem ff5_nn (h1 : O.le K.zero K.one) : ∀ N, O.le K.zero (ff5 K (cN K N))
  | 0 => N0Close.le_eq K O _ _ (by unfold ff5; unfold SU2Char.cN; ring_z)
  | 1 => N0Close.le_eq K O _ _ (by unfold ff5; unfold SU2Char.cN; ring_z)
  | 2 => N0Close.le_eq K O _ _ (by unfold ff5; unfold SU2Char.cN; ring_z)
  | 3 => N0Close.le_eq K O _ _ (by unfold ff5; unfold SU2Char.cN; ring_z)
  | 4 => N0Close.le_eq K O _ _ (by unfold ff5; unfold SU2Char.cN; ring_z)
  | N + 5 => by
    rw [cN_add K N 5]
    have hc := BDom.cnn K O h1 N
    generalize cN K N = c at hc ⊢
    have e : ff5 K (K.add c (cN K 5)) = (K.mul (K.mul (K.mul (K.mul (K.add c (cN K 5)) (K.add c (cN K 4))) (K.add c (cN K 3))) (K.add c (cN K 2))) (K.add c (cN K 1))) := by
      unfold ff5
      unfold SU2Char.cN
      ring_z
    rw [e]
    exact (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (BinLow.fac_nn K O h1 c hc 5) (BinLow.fac_nn K O h1 c hc 4)) (BinLow.fac_nn K O h1 c hc 3)) (BinLow.fac_nn K O h1 c hc 2)) (BinLow.fac_nn K O h1 c hc 1))

theorem cN_succ (N : Nat) : cN K (N + 1) = K.add (cN K N) K.one := by
  unfold SU2Char.cN
  show K.add K.one _ = _
  lib_ring

theorem low5 (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) : ∀ N,
    O.le (T5 K (cN K N) (K.neg x)) (K.mul (cN K 120) (pwR K (K.add K.one (K.neg x)) N))
  | 0 => N0Close.le_eq K O _ _ (by unfold T5; unfold SU2Char.cN; show _ = K.mul _ K.one; ring_z)
  | N + 1 => by
    have ih := low5 h1 x hx hx1 N
    have h1x : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ hx1
    have t := O.mul_le_mul_right _ _ _ ih h1x
    have hx6 : O.le K.zero (K.mul (K.mul (K.mul (K.mul (K.mul x x) x) x) x) x) := (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hx hx) hx) hx) hx) hx)
    have hd := O.mul_nonneg _ _ (ff5_nn K O h1 N) hx6
    have st := step5 K (cN K N) (K.neg x)
    rw [← cN_succ K N] at st
    have s := O.add_le_add _ _ _ _ (O.le_refl (T5 K (cN K (N + 1)) (K.neg x))) hd
    have e1 : K.add (T5 K (cN K (N + 1)) (K.neg x)) (K.mul (ff5 K (cN K N)) (K.mul (K.mul (K.mul (K.mul (K.mul x x) x) x) x) x))
        = K.mul (T5 K (cN K N) (K.neg x)) (K.add K.one (K.neg x)) := by
      rw [← st]
      generalize T5 K (cN K (N + 1)) (K.neg x) = A
      generalize ff5 K (cN K N) = f
      lib_ring
    rw [e1] at s
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_)))
    · lib_ring
    · show _ = K.mul (cN K 120) (K.mul (pwR K (K.add K.one (K.neg x)) N) (K.add K.one (K.neg x)))
      lib_ring

theorem up6 (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) : ∀ N,
    O.le (K.mul (cN K 720) (pwR K (K.add K.one (K.neg x)) N)) (BinLow.T6 K (cN K N) (K.neg x))
  | 0 => N0Close.le_eq K O _ _ (by unfold BinLow.T6; unfold SU2Char.cN; show K.mul _ K.one = _; ring_z)
  | N + 1 => by
    have ih := up6 h1 x hx hx1 N
    have h1x : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ hx1
    have t := O.mul_le_mul_right _ _ _ ih h1x
    have hx7 : O.le K.zero (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul x x) x) x) x) x) x) := (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hx hx) hx) hx) hx) hx) hx)
    have hd := O.mul_nonneg _ _ (BinLow.ff6_nn K O h1 N) hx7
    have st := BinLow.step K (cN K N) (K.neg x)
    rw [← cN_succ K N] at st
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul (BinLow.T6 K (cN K N) (K.neg x)) (K.add K.one (K.neg x)))) hd
    have e1 : K.add (K.mul (BinLow.T6 K (cN K N) (K.neg x)) (K.add K.one (K.neg x))) (K.mul (BinLow.ff6 K (cN K N)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul x x) x) x) x) x) x))
        = BinLow.T6 K (cN K (N + 1)) (K.neg x) := by
      rw [← st]
      generalize BinLow.T6 K (cN K (N + 1)) (K.neg x) = A
      generalize BinLow.ff6 K (cN K N) = f
      lib_ring
    rw [e1] at s
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) s))
    · show K.mul (cN K 720) (K.mul (pwR K (K.add K.one (K.neg x)) N) (K.add K.one (K.neg x))) = _
      lib_ring
    · lib_ring

end BinAlt

#print axioms BinAlt.step5
#print axioms BinAlt.ff5_nn
#print axioms BinAlt.cN_succ
#print axioms BinAlt.low5
#print axioms BinAlt.up6
