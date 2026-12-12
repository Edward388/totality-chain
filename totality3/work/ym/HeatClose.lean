/-
  ym/HeatClose — T45, G44a4 (closing inequalities, generic numeric step): for 0 ≤ f, X, Y with
  7f ≤ 8, 5X ≤ 3, 25Y ≤ 9 and a Nat inequality 64·3^{e₀}·9^{t₀}·P ≤ k·7·5^{e₀}·25^{t₀}·R,
    8 P f X^{e₀+d} Y^{t₀+s} ≤ k R.
  Lean 4 core only, no axioms.
-/
import ym.SecondRingAlg2
import ym.CertSound
import ym.HeatUpper

namespace HeatClose

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx0 : x ≠ K.zero) :
    ∀ e, pwR K x e ≠ K.zero
  | 0 => h10
  | e + 1 => SecondRingAlg.mul_ne K O _ _ (AreaLower.pw_nn K O x hx h1 e) (pw_ne h1 h10 x hx hx0 e) hx0

theorem le_one_of (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : R) (a b : Nat) (hab : b ≤ a + 1)
    (h : O.le (K.mul (cN K (a + 1)) X) (cN K b)) : O.le X K.one :=
  O.pos_cancel _ _ _ (SU2CharExp.cN_nn K O h1 _) (GridQ.cN_pos K O h1 h10 a) (by
    rw [K.mul_comm, K.one_mul]; exact O.le_trans _ _ _ h (SU2CharExp.cN_mono K O h1 b (a + 1) hab))

/-- (cX)^e ≤ d^e from cX ≤ d -/
theorem pow_scale (h1 : O.le K.zero K.one) (X : R) (hX0 : O.le K.zero X) (c d : Nat)
    (h : O.le (K.mul (cN K c) X) (cN K d)) (e : Nat) :
    O.le (K.mul (cN K (c ^ e)) (pwR K X e)) (cN K (d ^ e)) := by
  have := SU2Strong4D.pw_mono K O h1 _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 c) hX0) h e
  rw [GKS2.pwR_mul, GridCell.cN_pow, GridCell.cN_pow] at this
  exact this

theorem gen (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (f X Y : R)
    (hf0 : O.le K.zero f) (hf : O.le (K.mul (cN K 7) f) (cN K 8))
    (hX0 : O.le K.zero X) (hX : O.le (K.mul (cN K 5) X) (cN K 3))
    (hY0 : O.le K.zero Y) (hY : O.le (K.mul (cN K 25) Y) (cN K 9))
    (e0 d t0 s P k Rr : Nat)
    (hN : 64 * 3 ^ e0 * 9 ^ t0 * P ≤ k * (7 * 5 ^ e0 * 25 ^ t0) * Rr) :
    O.le (K.mul (cN K 8) (K.mul (cN K P) (K.mul f (K.mul (pwR K X (e0 + d)) (pwR K Y (t0 + s))))))
      (K.mul (cN K k) (cN K Rr)) := by
  have n := fun k => SU2CharExp.cN_nn K O h1 k
  have X1 := le_one_of K O h1 h10 X 4 3 (by decide) hX
  have Y1 := le_one_of K O h1 h10 Y 24 9 (by decide) hY
  have px := SmallQ.pw_anti K O h1 X hX0 X1 e0 d
  have py := SmallQ.pw_anti K O h1 Y hY0 Y1 t0 s
  have pX0 := AreaLower.pw_nn K O X hX0 h1
  have pY0 := AreaLower.pw_nn K O Y hY0 h1
  have sx := pow_scale K O h1 X hX0 5 3 hX e0
  have sy := pow_scale K O h1 Y hY0 25 9 hY t0
  -- (5^e0 X^e)(25^t0 Y^t)(7 f) ≤ 3^e0 9^t0 8
  have a1 : O.le (K.mul (cN K (5 ^ e0)) (pwR K X (e0 + d))) (cN K (3 ^ e0)) :=
    O.le_trans _ _ _ (by
      have := O.mul_le_mul_right _ _ (cN K (5 ^ e0)) px (n _)
      rw [K.mul_comm, K.mul_comm (pwR K X e0)] at this; exact this) sx
  have a2 : O.le (K.mul (cN K (25 ^ t0)) (pwR K Y (t0 + s))) (cN K (9 ^ t0)) :=
    O.le_trans _ _ _ (by
      have := O.mul_le_mul_right _ _ (cN K (25 ^ t0)) py (n _)
      rw [K.mul_comm, K.mul_comm (pwR K Y t0)] at this; exact this) sy
  have b1 := O.mul_le_mul_right _ _ (K.mul (cN K (25 ^ t0)) (pwR K Y (t0 + s))) a1 (O.mul_nonneg _ _ (n (25 ^ t0)) (pY0 (t0 + s)))
  have b2 := O.mul_le_mul_right _ _ (cN K (3 ^ e0)) a2 (n _)
  have b12 := O.le_trans _ _ _ b1 (by rw [K.mul_comm (cN K (3 ^ e0))]; exact b2)
  have c1 := O.mul_le_mul_right _ _ (K.mul (cN K 7) f) b12 (O.mul_nonneg _ _ (n 7) hf0)
  have c2 := O.mul_le_mul_right _ _ (K.mul (cN K (9 ^ t0)) (cN K (3 ^ e0))) hf
    (O.mul_nonneg _ _ (n _) (n _))
  have c12 := O.le_trans _ _ _ c1 (by rw [K.mul_comm _ (K.mul (cN K 7) f)]; exact c2)
  have d1 := O.mul_le_mul_right _ _ (K.mul (cN K 8) (cN K P)) c12 (O.mul_nonneg _ _ (n 8) (n P))
  have hN' := SU2CharExp.cN_mono K O h1 _ _ hN
  rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul,
    SU2CharExp.cN_mul, SU2CharExp.cN_mul] at hN'
  have t := O.le_trans _ _ _ d1 (by
    rw [show K.mul (K.mul (cN K 8) (K.mul (cN K (9 ^ t0)) (cN K (3 ^ e0)))) (K.mul (cN K 8) (cN K P))
      = K.mul (K.mul (K.mul (cN K 64) (cN K (3 ^ e0))) (cN K (9 ^ t0))) (cN K P) by unfold cN; lib_ring]
    exact hN')
  rw [show K.mul (K.mul (K.mul (K.mul (cN K (5 ^ e0)) (pwR K X (e0 + d))) (K.mul (cN K (25 ^ t0)) (pwR K Y (t0 + s))))
        (K.mul (cN K 7) f)) (K.mul (cN K 8) (cN K P))
      = K.mul (K.mul (cN K 8) (K.mul (cN K P) (K.mul f (K.mul (pwR K X (e0 + d)) (pwR K Y (t0 + s))))))
          (K.mul (cN K 7) (K.mul (cN K (5 ^ e0)) (cN K (25 ^ t0)))) by lib_ring,
    show K.mul (K.mul (cN K k) (K.mul (K.mul (cN K 7) (cN K (5 ^ e0))) (cN K (25 ^ t0)))) (cN K Rr)
      = K.mul (K.mul (cN K k) (cN K Rr)) (K.mul (cN K 7) (K.mul (cN K (5 ^ e0)) (cN K (25 ^ t0)))) by lib_ring] at t
  have p5 : cN K (5 ^ e0) ≠ K.zero := by rw [← GridCell.cN_pow]; exact pw_ne K O h1 h10 _ (n 5) (GridQ.cN_pos K O h1 h10 4) e0
  have p25 : cN K (25 ^ t0) ≠ K.zero := by rw [← GridCell.cN_pow]; exact pw_ne K O h1 h10 _ (n 25) (GridQ.cN_pos K O h1 h10 24) t0
  exact O.pos_cancel _ _ _ (O.mul_nonneg _ _ (n 7) (O.mul_nonneg _ _ (n _) (n _)))
    (SecondRingAlg.mul_ne K O _ _ (n 7) (GridQ.cN_pos K O h1 h10 6) (SecondRingAlg.mul_ne K O _ _ (n _) p5 p25)) t

/-- 5Q ≤ 3 ⇒ 7(1 + 3Q⁶) ≤ 8 -/
theorem f_bound (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h5 : O.le (K.mul (cN K 5) Q) (cN K 3)) :
    O.le (K.mul (cN K 7) (K.add K.one (K.mul (cN K 3) (pwR K Q 6)))) (cN K 8) := by
  have n := fun k => SU2CharExp.cN_nn K O h1 k
  have s6 := pow_scale K O h1 Q hQ0 5 3 h5 6
  -- 21 · 5⁶ Q⁶ ≤ 21 · 3⁶ ≤ 5⁶
  have a := O.mul_le_mul_right _ _ (cN K 21) s6 (n 21)
  rw [← SU2CharExp.cN_mul] at a
  have b := O.le_trans _ _ _ a (SU2CharExp.cN_mono K O h1 (3 ^ 6 * 21) (5 ^ 6) (by decide))
  have c : O.le (K.mul (K.mul (cN K 21) (pwR K Q 6)) (cN K (5 ^ 6))) (K.mul K.one (cN K (5 ^ 6))) := by
    rw [K.one_mul, show K.mul (K.mul (cN K 21) (pwR K Q 6)) (cN K (5 ^ 6)) = K.mul (K.mul (cN K (5 ^ 6)) (pwR K Q 6)) (cN K 21) by lib_ring]
    exact b
  have p56 : cN K (5 ^ 6) ≠ K.zero := by rw [← GridCell.cN_pow]; exact pw_ne K O h1 h10 _ (n 5) (GridQ.cN_pos K O h1 h10 4) 6
  have d := O.pos_cancel _ _ _ (n _) p56 c
  have e := O.add_le_add _ _ _ _ (O.le_refl (cN K 7)) d
  rw [show K.add (cN K 7) (K.mul (cN K 21) (pwR K Q 6)) = K.mul (cN K 7) (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) by
    unfold cN; lib_ring, show K.add (cN K 7) K.one = cN K 8 by unfold cN; lib_ring] at e
  exact e

/-- **per-pair heat inequality** (n = 2m+t): 4(n+2) q^{2n+3}(1+3Q⁶) H_m ≤ k(n+1) H_{m+1}, given the Nat condition -/
theorem heat_m (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q q : R) (hQ0 : O.le K.zero Q)
    (h5 : O.le (K.mul (cN K 5) Q) (cN K 3)) (hq0 : O.le K.zero q)
    (hq3 : O.le (pwR K q 3) (K.mul (cN K 2) (pwR K Q 6)))
    (hq2 : O.le (K.mul (cN K 5) (K.mul q q)) (K.mul (cN K 8) (pwR K Q 4))) (m t k : Nat)
    (hN : 64 * 3 ^ 0 * 9 ^ (2 * m + t + t) * (8 ^ (2 * m + t) * ((2 * m + t + 2) * (m + 1)))
      ≤ k * (7 * 5 ^ 0 * 25 ^ (2 * m + t + t)) * (5 ^ (2 * m + t) * ((2 * m + t + 1) * (m + 2)))) :
    O.le (K.mul (cN K 4) (K.mul (cN K (2 * m + t + 2)) (K.mul (pwR K q (3 + (2 * m + t) * 2))
        (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (SecondRingC1.hH K Q m)))))
      (K.mul (cN K k) (K.mul (cN K (2 * m + t + 1)) (SecondRingC1.hH K Q (m + 1)))) := by
  have n := fun k => SU2CharExp.cN_nn K O h1 k
  generalize hn : 2 * m + t = N at hN ⊢
  have f0 : O.le K.zero (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) := by
    have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (n 3) (AreaLower.pw_nn K O Q hQ0 h1 6))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have hf := f_bound K O h1 h10 Q hQ0 h5
  -- Y = Q², 25Y ≤ 9
  have hY : O.le (K.mul (cN K 25) (K.mul Q Q)) (cN K 9) := by
    have := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (n 5) hQ0) h5
    rw [show K.mul (K.mul (cN K 5) Q) (K.mul (cN K 5) Q) = K.mul (cN K 25) (K.mul Q Q) by unfold cN; lib_ring,
      show K.mul (cN K 3) (cN K 3) = cN K 9 by unfold cN; lib_ring] at this
    exact this
  have g := gen K O h1 h10 _ K.zero (K.mul Q Q) f0 hf (O.le_refl _) (by
      rw [show K.mul (cN K 5) K.zero = K.zero by lib_ring]; exact n 3)
    (O.mul_nonneg _ _ hQ0 hQ0) hY 0 0 (N + t) 0 _ k _ hN
  -- q^{3+2N} 5^N ≤ 2 Q⁶ 8^N Q^{4N}
  have pq := SU2Strong4D.pw_mono K O h1 _ _ (O.mul_nonneg _ _ (n 5) (O.mul_nonneg _ _ hq0 hq0)) hq2 N
  rw [GKS2.pwR_mul K (cN K 5) (K.mul q q) N, GKS2.pwR_mul K (cN K 8) (pwR K Q 4) N, GridCell.cN_pow, GridCell.cN_pow] at pq
  have q3n := AreaLower.pw_nn K O q hq0 h1 3
  have Q6n := AreaLower.pw_nn K O Q hQ0 h1 6
  have qq := O.mul_le_mul_right _ _ (K.mul (cN K (5 ^ N)) (pwR K (K.mul q q) N)) hq3 (O.mul_nonneg _ _ (n _) (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ hq0 hq0) h1 N))
  have qq2 := O.mul_le_mul_right _ _ (K.mul (cN K 2) (pwR K Q 6)) pq (O.mul_nonneg _ _ (n 2) Q6n)
  have hqb := O.le_trans _ _ _ qq (by
    rw [show K.mul (K.mul (cN K 2) (pwR K Q 6)) (K.mul (cN K (5 ^ N)) (pwR K (K.mul q q) N))
      = K.mul (K.mul (cN K (5 ^ N)) (pwR K (K.mul q q) N)) (K.mul (cN K 2) (pwR K Q 6)) by lib_ring]; exact qq2)
  -- now assemble with H_m = (m+1)P, H_{m+1} = (m+2) P Q^{4m+6}
  have e4 : K.mul (pwR K (pwR K Q 4) N) (pwR K Q 6) = K.mul (pwR K (K.mul Q Q) (N + t + 0)) (pwR K Q (4 * m + 6)) := by
    rw [Migdal.pw_pw, TripleCoef.pw2, TripleCoef.pwc K Q _ _ (4 * N + 6) rfl,
      TripleCoef.pwc K Q _ _ (4 * N + 6) (by rw [← hn]; lib_nat)]
  have eq3 : pwR K q (3 + N * 2) = K.mul (pwR K q 3) (pwR K (K.mul q q) N) := by
    rw [GKS.pwR_add, TripleCoef.pw2, show N * 2 = N + N by lib_nat]
  unfold SecondRingC1.hH
  have eE : (m + 1) * (m + 1 + 2) + (m + 1) * (m + 1 + 2) = (m * (m + 2) + m * (m + 2)) + (4 * m + 6) := by lib_nat
  rw [eq3, eE, GKS.pwR_add K Q (m * (m + 2) + m * (m + 2)) (4 * m + 6)]
  generalize hP : pwR K Q (m * (m + 2) + m * (m + 2)) = P
  have hP0 : O.le K.zero P := hP ▸ AreaLower.pw_nn K O Q hQ0 h1 _
  generalize hF : K.add K.one (K.mul (cN K 3) (pwR K Q 6)) = F at f0 g
  -- multiply hqb by 4(N+2) F (m+1) P
  have cfac : O.le K.zero (K.mul (K.mul (cN K 4) (cN K (N + 2))) (K.mul F (K.mul (cN K (m + 1)) P))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (n 4) (n _)) (O.mul_nonneg _ _ f0 (O.mul_nonneg _ _ (n _) hP0))
  have s1 := O.mul_le_mul_right _ _ _ hqb cfac
  have gz : pwR K K.zero (0 + 0) = K.one := rfl
  rw [gz] at g
  have s2 := O.mul_le_mul_right _ _ (K.mul (pwR K Q (4 * m + 6)) P) g
    (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) hP0)
  rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul] at s2
  have t := O.le_trans _ _ _ s1 (by
    rw [show K.mul (K.mul (K.mul (cN K (8 ^ N)) (pwR K (pwR K Q 4) N)) (K.mul (cN K 2) (pwR K Q 6)))
          (K.mul (K.mul (cN K 4) (cN K (N + 2))) (K.mul F (K.mul (cN K (m + 1)) P)))
        = K.mul (K.mul (cN K 8) (K.mul (K.mul (cN K (8 ^ N)) (K.mul (cN K (N + 2)) (cN K (m + 1))))
            (K.mul F (K.mul K.one (pwR K (K.mul Q Q) (N + t + 0)))))) (K.mul (pwR K Q (4 * m + 6)) P) by
          rw [show K.mul (K.mul (K.mul (cN K (8 ^ N)) (pwR K (pwR K Q 4) N)) (K.mul (cN K 2) (pwR K Q 6)))
                (K.mul (K.mul (cN K 4) (cN K (N + 2))) (K.mul F (K.mul (cN K (m + 1)) P)))
              = K.mul (K.mul (cN K 8) (K.mul (K.mul (cN K (8 ^ N)) (K.mul (cN K (N + 2)) (cN K (m + 1)))) F))
                  (K.mul (K.mul (pwR K (pwR K Q 4) N) (pwR K Q 6)) P) by unfold cN; lib_ring, e4]
          lib_ring]
    exact s2)
  rw [show K.mul (K.mul (pwR K q 3) (K.mul (cN K (5 ^ N)) (pwR K (K.mul q q) N)))
        (K.mul (K.mul (cN K 4) (cN K (N + 2))) (K.mul F (K.mul (cN K (m + 1)) P)))
      = K.mul (K.mul (cN K 4) (K.mul (cN K (N + 2)) (K.mul (K.mul (pwR K q 3) (pwR K (K.mul q q) N))
          (K.mul F (K.mul (cN K (m + 1)) P))))) (cN K (5 ^ N)) by lib_ring,
    show K.mul (K.mul (cN K k) (K.mul (cN K (5 ^ N)) (K.mul (cN K (N + 1)) (cN K (m + 2))))) (K.mul (pwR K Q (4 * m + 6)) P)
      = K.mul (K.mul (cN K k) (K.mul (cN K (N + 1)) (K.mul (cN K (m + 2)) (K.mul P (pwR K Q (4 * m + 6))))))
          (cN K (5 ^ N)) by lib_ring] at t
  have p5 : cN K (5 ^ N) ≠ K.zero := by rw [← GridCell.cN_pow]; exact pw_ne K O h1 h10 _ (n 5) (GridQ.cN_pos K O h1 h10 4) N
  exact O.pos_cancel _ _ _ (n _) p5 t


end HeatClose

#print axioms HeatClose.pw_ne
#print axioms HeatClose.le_one_of
#print axioms HeatClose.pow_scale
#print axioms HeatClose.gen
#print axioms HeatClose.f_bound
#print axioms HeatClose.heat_m
