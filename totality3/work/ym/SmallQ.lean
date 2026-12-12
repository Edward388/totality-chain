/-
  ym/SmallQ — T45, G44 route 8 (small-Q part, finite + geometric tail): if Q ≥ 0 and Q³ ≤ 1/4 (Q ≤ 0.63), then for every
  truncation M ≥ 1
    Σ_{m=1}^{M} 4m(m+1) Q^{4m²+4m+1}  ≤  Σ_{m=1}^{M} 4m² Q^{4m²+2},
  i.e. T(Q) ≥ 0 (one heat bond move gives s_eff ≥ s/2) in the strong-coupling range. The negative terms halve from one m
  to the next, so they sum to ≤ 2·8Q⁹ ≤ 4Q⁶. Lean 4 core only, no axioms.
-/
import ym.AltSum
import ym.Tail

namespace SmallQ

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- negative term, index m+1: 4(m+1)(m+2) Q^{4(m+1)²+4(m+1)+1} -/
def tN (Q : R) (m : Nat) : R := K.mul (cN K (4 * ((m + 1) * (m + 2)))) (pwR K Q (4 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1))

/-- positive term, index m+1: 4(m+1)² Q^{4(m+1)²+2} -/
def tP (Q : R) (m : Nat) : R := K.mul (cN K (4 * ((m + 1) * (m + 1)))) (pwR K Q (4 * ((m + 1) * (m + 1)) + 2))

def sumF (f : Nat → R) : Nat → Nat → R
  | _, 0 => K.zero
  | m, n + 1 => K.add (f m) (sumF f (m + 1) n)

theorem two_pow_h (h : R) (hh : K.add h h = K.one) : ∀ k, K.mul (cN K (2 ^ k)) (pwR K h k) = K.one
  | 0 => by show K.mul (cN K 1) K.one = K.one; rw [SU2CharExp.cN_one, K.one_mul]
  | k + 1 => by
    rw [show 2 ^ (k + 1) = 2 ^ k * 2 from rfl, SU2CharExp.cN_mul]
    show K.mul (K.mul (cN K (2 ^ k)) (cN K 2)) (K.mul (pwR K h k) h) = K.one
    have e2 : cN K 2 = K.add K.one K.one := by
      rw [show (2 : Nat) = 1 + 1 from rfl, cN_add, SU2CharExp.cN_one]
    rw [show K.mul (K.mul (cN K (2 ^ k)) (cN K 2)) (K.mul (pwR K h k) h)
        = K.mul (K.mul (cN K (2 ^ k)) (pwR K h k)) (K.mul (cN K 2) h) by lib_ring, two_pow_h h hh k, e2,
      show K.mul (K.add K.one K.one) h = K.add h h by lib_ring, hh, K.one_mul]

theorem pw_anti (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (a j : Nat) :
    O.le (pwR K Q (a + j)) (pwR K Q a) := by
  rw [GKS.pwR_add]
  have := O.mul_le_mul_right _ _ _ (Tail.pw_le_one K O h1 Q hQ0 hQ1 j) (AreaLower.pw_nn K O Q hQ0 h1 a)
  rw [K.one_mul, K.mul_comm] at this; exact this

/-- each negative term is at most half the previous one -/
theorem ratio (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (h16 : O.le (pwR K Q 16) (pwR K h 6)) (m : Nat) :
    O.le (K.add (tN K Q (m + 1)) (tN K Q (m + 1))) (tN K Q m) := by
  have eE : 4 * ((m + 1 + 1) * (m + 1 + 1)) + 4 * (m + 1 + 1) + 1 = (4 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1) + (16 + 8 * m) := by lib_nat
  have hY : O.le (pwR K Q (16 + 8 * m)) (pwR K h 6) := O.le_trans _ _ _ (pw_anti K O h1 Q hQ0 hQ1 16 (8 * m)) h16
  have eC : cN K (4 * ((m + 1 + 1) * (m + 1 + 2))) = K.mul (cN K (4 * (m + 2))) (cN K (m + 3)) := by
    rw [← SU2CharExp.cN_mul]; congr 1; lib_nat
  have eT : cN K (4 * ((m + 1) * (m + 2))) = K.mul (cN K (4 * (m + 2))) (cN K (m + 1)) := by
    rw [← SU2CharExp.cN_mul]; congr 1; lib_nat
  -- 2 (m+3) h⁶ ≤ m+1
  have c64 := two_pow_h K h hh 6
  have hc : O.le (K.mul (cN K (2 * (m + 3))) (pwR K h 6)) (cN K (m + 1)) := by
    have mono := SU2CharExp.cN_mono K O h1 (2 * (m + 3)) (2 ^ 6 * (m + 1)) (by
      show 2 * (m + 3) ≤ 64 * (m + 1)
      exact Nat.le_of_lt_succ (Nat.lt_succ_of_le (by
        rw [show 64 * (m + 1) = 2 * (m + 3) + (62 * m + 58) by lib_nat]; exact Nat.le_add_right _ _)))
    have s := O.mul_le_mul_right _ _ _ mono (AreaLower.pw_nn K O h h0 h1 6)
    rw [SU2CharExp.cN_mul K (2 ^ 6), show K.mul (K.mul (cN K (2 ^ 6)) (cN K (m + 1))) (pwR K h 6)
      = K.mul (cN K (m + 1)) (K.mul (cN K (2 ^ 6)) (pwR K h 6)) by lib_ring, c64, K.mul_comm (cN K (m + 1)), K.one_mul] at s
    exact s
  unfold tN
  rw [eE, GKS.pwR_add, eC, eT]
  have nX := AreaLower.pw_nn K O Q hQ0 h1 (4 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1)
  have nA := SU2CharExp.cN_nn K O h1 (4 * (m + 2))
  have nB := SU2CharExp.cN_nn K O h1 (m + 3)
  generalize pwR K Q (4 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1) = X at nX ⊢
  generalize pwR K Q (16 + 8 * m) = Y at hY ⊢
  -- LHS = A·(2(m+3))·X·Y ≤ A·(2(m+3))·X·h⁶ ≤ A·(m+1)·X
  have e2 : cN K (2 * (m + 3)) = K.add (cN K (m + 3)) (cN K (m + 3)) := by
    rw [show 2 * (m + 3) = (m + 3) + (m + 3) by lib_nat, cN_add]
  rw [e2] at hc
  have n2 : O.le K.zero (K.mul (K.mul (cN K (4 * (m + 2))) (K.add (cN K (m + 3)) (cN K (m + 3)))) X) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ nA (by have := O.add_le_add _ _ _ _ nB nB; rw [K.zero_add] at this; exact this)) nX
  have s1 := O.mul_le_mul_right _ _ _ hY n2
  have s2 := O.mul_le_mul_right _ _ _ hc (O.mul_nonneg _ _ nA nX)
  have l1 : K.add (K.mul (K.mul (cN K (4 * (m + 2))) (cN K (m + 3))) (K.mul X Y)) (K.mul (K.mul (cN K (4 * (m + 2))) (cN K (m + 3))) (K.mul X Y))
      = K.mul Y (K.mul (K.mul (cN K (4 * (m + 2))) (K.add (cN K (m + 3)) (cN K (m + 3)))) X) := by lib_ring
  have l2 : K.mul (pwR K h 6) (K.mul (K.mul (cN K (4 * (m + 2))) (K.add (cN K (m + 3)) (cN K (m + 3)))) X)
      = K.mul (K.mul (K.add (cN K (m + 3)) (cN K (m + 3))) (pwR K h 6)) (K.mul (cN K (4 * (m + 2))) X) := by lib_ring
  have l3 : K.mul (cN K (m + 1)) (K.mul (cN K (4 * (m + 2))) X) = K.mul (K.mul (cN K (4 * (m + 2))) (cN K (m + 1))) X := by lib_ring
  rw [l1]
  rw [l2] at s1; rw [l3] at s2
  exact O.le_trans _ _ _ s1 s2

theorem tN_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (m : Nat) : O.le K.zero (tN K Q m) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)

/-- the negative sum is at most twice its first term -/
theorem neg_le (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (h16 : O.le (pwR K Q 16) (pwR K h 6)) :
    ∀ n m, O.le (sumF K (tN K Q) m n) (K.add (tN K Q m) (tN K Q m))
  | 0, m => by
    show O.le K.zero _
    have := O.add_le_add _ _ _ _ (tN_nn K O h1 Q hQ0 m) (tN_nn K O h1 Q hQ0 m); rw [K.zero_add] at this; exact this
  | n + 1, m => by
    have ih := neg_le h1 h hh h0 Q hQ0 hQ1 h16 n (m + 1)
    have r := ratio K O h1 h hh h0 Q hQ0 hQ1 h16 m
    exact O.add_le_add _ _ _ _ (O.le_refl _) (O.le_trans _ _ _ ih r)

theorem tP_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (m : Nat) : O.le K.zero (tP K Q m) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)

theorem sum_nn (f : Nat → R) (hf : ∀ m, O.le K.zero (f m)) : ∀ n m, O.le K.zero (sumF K f m n)
  | 0, _ => O.le_refl _
  | n + 1, m => by
    have := O.add_le_add _ _ _ _ (hf m) (sum_nn f hf n (m + 1)); rw [K.zero_add] at this; exact this

/-- **small-Q part of G44**: Q ≤ 1, Q³ ≤ 1/4 (h = ½) ⇒ Σ_{m≤M} 4m(m+1)Q^{4m²+4m+1} ≤ Σ_{m≤M} 4m²Q^{4m²+2} -/
theorem small_q (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (hQ3 : O.le (pwR K Q 3) (pwR K h 2)) (M : Nat) :
    O.le (sumF K (tN K Q) 0 (M + 1)) (sumF K (tP K Q) 0 (M + 1)) := by
  have c4 := two_pow_h K h hh 2
  have hh1 : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  -- Q¹⁶ ≤ Q¹⁵ = (Q³)⁵ ≤ (h²)⁵ = h¹⁰ ≤ h⁶
  have h16 : O.le (pwR K Q 16) (pwR K h 6) := by
    have a := pw_anti K O h1 Q hQ0 hQ1 15 1
    have b := SU2Strong4D.pw_mono K O h1 _ _ (AreaLower.pw_nn K O Q hQ0 h1 3) hQ3 5
    rw [Migdal.pw_pw, Migdal.pw_pw] at b
    have c := pw_anti K O h1 h h0 hh1 6 4
    exact O.le_trans _ _ _ a (O.le_trans _ _ _ b c)
  have neg := neg_le K O h1 h hh h0 Q hQ0 hQ1 h16 (M + 1) 0
  have pos : O.le (tP K Q 0) (sumF K (tP K Q) 0 (M + 1)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl (tP K Q 0)) (sum_nn K O _ (tP_nn K O h1 Q hQ0) M 1)
    rw [DetChain.add_zero'] at this; exact this
  -- 2·tN 0 = 16 Q⁹ ≤ 4 Q⁶ = tP 0
  have key : O.le (K.add (tN K Q 0) (tN K Q 0)) (tP K Q 0) := by
    unfold tN tP
    have e1 : K.add (K.mul (cN K (4 * ((0 + 1) * (0 + 2)))) (pwR K Q (4 * ((0 + 1) * (0 + 1)) + 4 * (0 + 1) + 1)))
        (K.mul (cN K (4 * ((0 + 1) * (0 + 2)))) (pwR K Q (4 * ((0 + 1) * (0 + 1)) + 4 * (0 + 1) + 1)))
        = K.mul (K.mul (cN K 4) (pwR K Q 6)) (K.mul (cN K (2 ^ 2)) (pwR K Q 3)) := by
      rw [show 4 * ((0 + 1) * (0 + 1)) + 4 * (0 + 1) + 1 = 6 + 3 from rfl, GKS.pwR_add,
        show 4 * ((0 + 1) * (0 + 2)) = 8 from rfl, show (2 : Nat) ^ 2 = 4 from rfl]
      have e : K.mul (cN K 4) (cN K 4) = K.add (cN K 8) (cN K 8) := by
        rw [← SU2CharExp.cN_mul, ← cN_add]
      rw [show K.mul (K.mul (cN K 4) (pwR K Q 6)) (K.mul (cN K 4) (pwR K Q 3))
          = K.mul (K.mul (cN K 4) (cN K 4)) (K.mul (pwR K Q 6) (pwR K Q 3)) by lib_ring, e]
      generalize cN K 8 = a; generalize K.mul (pwR K Q 6) (pwR K Q 3) = b
      lib_ring
    rw [e1, show 4 * ((0 + 1) * (0 + 1)) + 2 = 6 from rfl, show 4 * ((0 + 1) * (0 + 1)) = 4 from rfl]
    have nn := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (AreaLower.pw_nn K O Q hQ0 h1 6)
    have s := O.mul_le_mul_right _ _ _ hQ3 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (2 ^ 2)) nn)
    rw [show K.mul (pwR K h 2) (K.mul (cN K (2 ^ 2)) (K.mul (cN K 4) (pwR K Q 6)))
        = K.mul (K.mul (cN K 4) (pwR K Q 6)) (K.mul (cN K (2 ^ 2)) (pwR K h 2)) by lib_ring, c4,
      show K.mul (pwR K Q 3) (K.mul (cN K (2 ^ 2)) (K.mul (cN K 4) (pwR K Q 6)))
        = K.mul (K.mul (cN K 4) (pwR K Q 6)) (K.mul (cN K (2 ^ 2)) (pwR K Q 3)) by lib_ring,
      K.mul_comm _ K.one, K.one_mul] at s
    exact s
  exact O.le_trans _ _ _ neg (O.le_trans _ _ _ key pos)

end SmallQ
#print axioms SmallQ.small_q
#print axioms SmallQ.two_pow_h
#print axioms SmallQ.ratio
#print axioms SmallQ.neg_le
