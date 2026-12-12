/-
  ym/N0CellA — T45, G78m 6f-A′-1d (core2 cells): a Nat-scaled lower bound for ϑ₃⁽ᴺ⁾(y) from Q(1 − y) ≤ a.
    pw_mul      (a b)^n = a^n b^n
    term_low    Q ≥ 1, Q(1 − y) ≤ a, c a ≤ Q  ⇒  (Q − c a)^c ≤ Q^c · y^{c²}          (Th3Pow.sq_low, base monotone)
    th3Q Q a K  = Q·th3Q Q a (K−1) + 2 (Q − K a)^K,  th3Q Q a 0 = 1   (Nat; = Q^K Σ_{|c| ≤ K} (1 − c a/Q)^{|c|})
    th3Q_tU     K a ≤ Q  ⇒  th3Q Q a K ≤ Q^K · ϑ₃⁽ᴷ⁾(y)
    th3Q_le     K a ≤ Q, K ≤ N  ⇒  th3Q Q a K ≤ Q^K · ϑ₃⁽ᴺ⁾(y)
  Lean 4 core only, no axioms.
-/
import ym.N0Core
import ym.Th3Pow
import ym.PairCert
import lib.NatSub

namespace N0CellA

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_mul (a b : R) : ∀ n, pwR K (K.mul a b) n = K.mul (pwR K a n) (pwR K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pwR K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pwR K a n) a) (K.mul (pwR K b n) b)
    rw [pw_mul a b n]
    generalize pwR K a n = A; generalize pwR K b n = B; lib_ring

theorem cN_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : Nat) (hQ : 1 ≤ Q) :
    O.le K.one (cN K Q) ∧ cN K Q ≠ K.zero := by
  have m := SU2CharExp.cN_mono K O h1 1 Q hQ
  rw [SU2CharExp.cN_one K] at m
  exact ⟨m, fun e => by rw [e] at m; exact h10 (O.le_antisymm _ _ m h1)⟩

/-- one term: (Q − c a)^c ≤ Q^c y^{c²} -/
theorem term_low (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one)
    (Q a c : Nat) (hQ : 1 ≤ Q) (ha : O.le (K.mul (cN K Q) (K.add K.one (K.neg y))) (cN K a)) (hc : c * a ≤ Q) :
    O.le (cN K ((Q - c * a) ^ c)) (K.mul (cN K (Q ^ c)) (pwR K y (c * c))) := by
  have e : c * a + (Q - c * a) = Q := LibNatSub.add_sub_of_le hc
  have eQ : cN K Q = K.add (K.mul (cN K c) (cN K a)) (cN K (Q - c * a)) := by
    rw [← SU2CharExp.cN_mul K, ← SU2Char.cN_add K, e]
  -- r ≤ Q (1 − c (1 − y))
  have m := O.mul_le_mul_right _ _ _ ha (SU2CharExp.cN_nn K O h1 c)
  have hb : O.le (cN K (Q - c * a))
      (K.mul (cN K Q) (K.add K.one (K.neg (K.mul (cN K c) (K.add K.one (K.neg y)))))) := by
    have s := O.add_le_add _ _ _ _ m (O.le_refl (K.add (cN K (Q - c * a)) (K.neg (K.mul (K.mul (cN K Q) (K.add K.one (K.neg y))) (cN K c)))))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · generalize cN K (Q - c * a) = r; generalize K.mul (K.mul (cN K Q) (K.add K.one (K.neg y))) (cN K c) = t; lib_ring
    · rw [eQ]; generalize cN K (Q - c * a) = r; generalize cN K c = C; generalize cN K a = A; lib_ring
  have hQp := cN_pos K O h1 h10 Q hQ
  have hz : O.le K.zero (K.add K.one (K.neg (K.mul (cN K c) (K.add K.one (K.neg y))))) := by
    apply O.pos_cancel _ _ _ (O.le_trans _ _ _ h1 hQp.1) hQp.2
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (SU2CharExp.cN_nn K O h1 (Q - c * a))
      (O.le_trans _ _ _ hb (N0Close.le_eq K O _ _ ?_)))
    · lib_ring
    · generalize K.add K.one (K.neg (K.mul (cN K c) (K.add K.one (K.neg y)))) = z; lib_ring
  have p1 := AreaG.pw_base_mono K O h1 _ _ (SU2CharExp.cN_nn K O h1 (Q - c * a)) hb c
  have p2 := Th3Pow.sq_low K O h1 y hy0 hy1 c hz
  have hQc : O.le K.zero (pwR K (cN K Q) c) := AreaLower.pw_nn K O _ (SU2CharExp.cN_nn K O h1 Q) h1 c
  have p3 := O.mul_le_mul_right _ _ _ p2 hQc
  rw [PairCert.cN_pow K (Q - c * a), PairCert.cN_pow K Q]
  rw [pw_mul K] at p1
  refine O.le_trans _ _ _ p1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ p3 (N0Close.le_eq K O _ _ ?_)))
  · exact K.mul_comm _ _
  · exact K.mul_comm _ _

/-- the Nat lower bound Q^K Σ_{|c| ≤ K} (1 − c a/Q)^{|c|} -/
def th3Q (Q a : Nat) : Nat → Nat
  | 0 => 1
  | K + 1 => Q * th3Q Q a K + ((Q - (K + 1) * a) ^ (K + 1) + (Q - (K + 1) * a) ^ (K + 1))

theorem th3Q_tU (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one)
    (Q a : Nat) (hQ : 1 ≤ Q) (ha : O.le (K.mul (cN K Q) (K.add K.one (K.neg y))) (cN K a)) :
    ∀ k, k * a ≤ Q → O.le (cN K (th3Q Q a k)) (K.mul (cN K (Q ^ k)) (ThetaBound3.th3 K y k))
  | 0, _ => by
    show O.le (cN K 1) (K.mul (cN K 1) (pwR K y 0))
    rw [SU2CharExp.cN_one K]
    exact N0Close.le_eq K O _ _ (by show K.one = K.mul K.one K.one; lib_ring)
  | k + 1, hk => by
    have hk' : k * a ≤ Q := Nat.le_trans (Nat.le.intro (show k * a + a = (k + 1) * a by lib_nat)) hk
    have ih := th3Q_tU h1 h10 y hy0 hy1 Q a hQ ha k hk'
    have t := term_low K O h1 h10 y hy0 hy1 Q a (k + 1) hQ ha hk
    rw [show Q ^ (k + 1) = Q ^ k * Q from rfl, SU2CharExp.cN_mul K (Q ^ k) Q] at t
    have i2 := O.mul_le_mul_right _ _ _ ih (SU2CharExp.cN_nn K O h1 Q)
    have s := O.add_le_add _ _ _ _ i2 (O.add_le_add _ _ _ _ t t)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · show cN K (Q * th3Q Q a k + ((Q - (k + 1) * a) ^ (k + 1) + (Q - (k + 1) * a) ^ (k + 1))) = _
      rw [SU2Char.cN_add K, SU2Char.cN_add K, SU2CharExp.cN_mul K Q]
      generalize cN K (th3Q Q a k) = T; generalize cN K ((Q - (k + 1) * a) ^ (k + 1)) = P; generalize cN K Q = q; lib_ring
    · show _ = K.mul (cN K (Q ^ k * Q)) (K.add (ThetaBound3.th3 K y k) (K.mul (AltDiff.two K) (pwR K y ((k + 1) * (k + 1)))))
      rw [SU2CharExp.cN_mul K, show AltDiff.two K = K.add K.one K.one from rfl]
      generalize cN K (Q ^ k) = A; generalize cN K Q = q; generalize ThetaBound3.th3 K y k = T
      generalize pwR K y ((k + 1) * (k + 1)) = P; lib_ring

/-- **ϑ₃ lower bound** at any truncation N ≥ K -/
theorem th3Q_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one)
    (Q a k n : Nat) (hQ : 1 ≤ Q) (ha : O.le (K.mul (cN K Q) (K.add K.one (K.neg y))) (cN K a)) (hk : k * a ≤ Q) :
    O.le (cN K (th3Q Q a k)) (K.mul (cN K (Q ^ k)) (ThetaBound3.th3 K y (k + n))) := by
  have t := th3Q_tU K O h1 h10 y hy0 hy1 Q a hQ ha k hk
  have mo := ThetaLow.tU_mono K O h1 (fun c => pwR K y (c * c)) (fun c => ThetaDup5.pw_nn K O y hy0 h1 (c * c)) k n
  have m := O.mul_le_mul_right _ _ _ mo (SU2CharExp.cN_nn K O h1 (Q ^ k))
  refine O.le_trans _ _ _ t (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.mul_comm _ _))
    (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ (K.mul_comm _ _))))

end N0CellA

#print axioms N0CellA.pw_mul
#print axioms N0CellA.cN_pos
#print axioms N0CellA.term_low
#print axioms N0CellA.th3Q_tU
#print axioms N0CellA.th3Q_le
