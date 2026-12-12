/-
  ym/BinLow — T45, G56e-4b5 [T1] (R2a): truncated binomial lower bound, used for the upper bound of the Boole end
  factor z = w^m q^{m²} (w = 1 − u, q = 1 − x):  (1 − a)^N·(1 + a)^N ≤ 1 and
      low   0 ≤ a  ⇒  T₆(N, a) ≤ 720·(1 + a)^N,   T₆(n, a) = Σ_{k ≤ 6} (720/k!)·n(n−1)⋯(n−k+1)·a^k
  (T₆(n+1) + n(n−1)⋯(n−5)·a⁷ = (1 + a)·T₆(n) is a polynomial identity; the dropped term is ≥ 0 for natural n).
  Lean 4 core only, no axioms.
-/
import ym.NegBin
import ym.RingZ

namespace BinLow

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- T₆(n, a) · (scaled by 6! = 720) -/
def T6 (n a : R) : R :=
  (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (cN K 720) (K.mul K.one K.one)) (K.mul (cN K 720) (K.mul (K.add n (K.neg (cN K 0))) a))) (K.mul (cN K 360) (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.mul a a)))) (K.mul (cN K 120) (K.mul (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.add n (K.neg (cN K 2)))) (K.mul (K.mul a a) a)))) (K.mul (cN K 30) (K.mul (K.mul (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.add n (K.neg (cN K 2)))) (K.add n (K.neg (cN K 3)))) (K.mul (K.mul (K.mul a a) a) a)))) (K.mul (cN K 6) (K.mul (K.mul (K.mul (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.add n (K.neg (cN K 2)))) (K.add n (K.neg (cN K 3)))) (K.add n (K.neg (cN K 4)))) (K.mul (K.mul (K.mul (K.mul a a) a) a) a)))) (K.mul (cN K 1) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.add n (K.neg (cN K 2)))) (K.add n (K.neg (cN K 3)))) (K.add n (K.neg (cN K 4)))) (K.add n (K.neg (cN K 5)))) (K.mul (K.mul (K.mul (K.mul (K.mul a a) a) a) a) a))))

/-- n(n−1)⋯(n−5) -/
def ff6 (n : R) : R := (K.mul (K.mul (K.mul (K.mul (K.mul (K.add n (K.neg (cN K 0))) (K.add n (K.neg (cN K 1)))) (K.add n (K.neg (cN K 2)))) (K.add n (K.neg (cN K 3)))) (K.add n (K.neg (cN K 4)))) (K.add n (K.neg (cN K 5))))

theorem step (n a : R) : K.add (T6 K (K.add n K.one) a) (K.mul (ff6 K n) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul a a) a) a) a) a) a)) = K.mul (T6 K n a) (K.add K.one a) := by
  unfold T6 ff6
  unfold SU2Char.cN
  ring_z

theorem fac_nn (h1 : O.le K.zero K.one) (c : R) (hc : O.le K.zero c) (k : Nat) : O.le K.zero (K.add c (cN K k)) :=
  O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ hc (BDom.cnn K O h1 k))

theorem ff6_nn (h1 : O.le K.zero K.one) : ∀ N, O.le K.zero (ff6 K (cN K N))
  | 0 => N0Close.le_eq K O _ _ (by unfold ff6; unfold SU2Char.cN; ring_z)
  | 1 => N0Close.le_eq K O _ _ (by unfold ff6; unfold SU2Char.cN; ring_z)
  | 2 => N0Close.le_eq K O _ _ (by unfold ff6; unfold SU2Char.cN; ring_z)
  | 3 => N0Close.le_eq K O _ _ (by unfold ff6; unfold SU2Char.cN; ring_z)
  | 4 => N0Close.le_eq K O _ _ (by unfold ff6; unfold SU2Char.cN; ring_z)
  | 5 => N0Close.le_eq K O _ _ (by unfold ff6; unfold SU2Char.cN; ring_z)
  | N + 6 => by
    rw [cN_add K N 6]
    have hc := BDom.cnn K O h1 N
    generalize cN K N = c at hc ⊢
    have e : ff6 K (K.add c (cN K 6)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.add c (cN K 6)) (K.add c (cN K 5))) (K.add c (cN K 4))) (K.add c (cN K 3))) (K.add c (cN K 2))) (K.add c (cN K 1))) := by
      unfold ff6
      unfold SU2Char.cN
      ring_z
    rw [e]
    exact (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (fac_nn K O h1 c hc 6) (fac_nn K O h1 c hc 5)) (fac_nn K O h1 c hc 4)) (fac_nn K O h1 c hc 3)) (fac_nn K O h1 c hc 2)) (fac_nn K O h1 c hc 1))

theorem low (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.zero a) : ∀ N,
    O.le (T6 K (cN K N) a) (K.mul (cN K 720) (pwR K (K.add K.one a) N))
  | 0 => N0Close.le_eq K O _ _ (by unfold T6; unfold SU2Char.cN; show _ = K.mul _ K.one; ring_z)
  | N + 1 => by
    have ih := low h1 a ha N
    have h1a : O.le K.zero (K.add K.one a) :=
      O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ h1 ha)
    have t := O.mul_le_mul_right _ _ _ ih h1a
    have ha7 : O.le K.zero (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul a a) a) a) a) a) a) := (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ ha ha) ha) ha) ha) ha) ha)
    have hd := O.mul_nonneg _ _ (ff6_nn K O h1 N) ha7
    have s := O.add_le_add _ _ _ _ (O.le_refl (T6 K (cN K (N + 1)) a)) hd
    rw [show cN K (N + 1) = K.add (cN K N) K.one from by unfold SU2Char.cN; show K.add K.one _ = _; lib_ring] at s ⊢
    rw [step K (cN K N) a] at s
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_)))
    · lib_ring
    · show _ = K.mul (cN K 720) (K.mul (pwR K (K.add K.one a) N) (K.add K.one a))
      lib_ring

end BinLow

#print axioms BinLow.step
#print axioms BinLow.fac_nn
#print axioms BinLow.ff6_nn
#print axioms BinLow.low
