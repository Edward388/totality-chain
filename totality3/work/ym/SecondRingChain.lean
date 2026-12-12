/-
  ym/SecondRingChain — T45, G48 (one heat step of the u chain, small Q, cross-multiplied form).
  For the heat list H_j = (j+1)Q^{2j(j+2)} (u(H) = H₁/(2H₀) = Q⁶) with 0 ≤ Q ≤ 1, 4Q³ ≤ 1 and
  108Q¹⁰ + 384Q⁴ ≤ 64, and c_n = C_n(L+2) its bond-moving coefficients:
    first ring   c₁² ≤ 4Q⁶c₀²            (u(H·H)² ≤ u(H)),
    second ring  2c₀A² ≤ c₁B²            (u(B·B)² ≤ u(B), SecondRingHeat),
    chain        A⁴ ≤ Q⁶B⁴               (u(B·B)⁴ ≤ u(H): after decimation u′ = u(B·B)⁴ ≤ u(H)).
  Lean 4 core only, no axioms.
-/
import ym.SecondRingHeat

namespace SecondRingChain

open YMChain LinkIntegral SU2Char QBinom SecondRingC1

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 4Q³ ≤ 1 gives H_{j+1} ≤ Q³ H_j -/
theorem hH_ratio3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h4 : O.le (K.mul (cN K 4) (pwR K Q 3)) K.one) (j : Nat) :
    O.le (hH K Q (j + 1)) (K.mul (pwR K Q 3) (hH K Q j)) := by
  unfold hH
  have eE : (j + 1) * (j + 1 + 2) + (j + 1) * (j + 1 + 2) = (j * (j + 2) + j * (j + 2)) + (6 + 4 * j) := by lib_nat
  rw [eE, GKS.pwR_add, show j + 1 + 1 = j + 2 from rfl]
  generalize hP : pwR K Q (j * (j + 2) + j * (j + 2)) = P
  have hP0 : O.le K.zero P := hP ▸ AreaLower.pw_nn K O Q hQ0 h1 _
  have q3 := AreaLower.pw_nn K O Q hQ0 h1 3
  have hr := SmallQ.pw_anti K O h1 Q hQ0 hQ1 6 (4 * j)
  have e6 : pwR K Q 6 = K.mul (pwR K Q 3) (pwR K Q 3) := GKS.pwR_add K Q 3 3
  rw [e6] at hr
  have nj2 := SU2CharExp.cN_nn K O h1 (j + 2)
  -- 4 (j+2) P Q^{6+4j} ≤ 4 (j+2) P Q³ Q³
  have s1 := O.mul_le_mul_right _ _ (K.mul (cN K 4) (K.mul (cN K (j + 2)) P)) hr
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (O.mul_nonneg _ _ nj2 hP0))
  -- (4Q³) (j+2) P Q³ ≤ (j+2) P Q³
  have s2 := O.mul_le_mul_right _ _ (K.mul (cN K (j + 2)) (K.mul P (pwR K Q 3))) h4
    (O.mul_nonneg _ _ nj2 (O.mul_nonneg _ _ hP0 q3))
  -- j + 2 ≤ 4 (j+1)
  have m := SU2CharExp.cN_mono K O h1 (j + 2) (4 * (j + 1)) (by
    show j + 2 ≤ 4 * (j + 1)
    rw [show 4 * (j + 1) = (j + 2) + (3 * j + 2) by lib_nat]; exact Nat.le_add_right _ _)
  rw [SU2CharExp.cN_mul] at m
  have s3 := O.mul_le_mul_right _ _ (K.mul P (pwR K Q 3)) m (O.mul_nonneg _ _ hP0 q3)
  have t := O.le_trans _ _ _ s1 (by
    rw [show K.mul (K.mul (pwR K Q 3) (pwR K Q 3)) (K.mul (cN K 4) (K.mul (cN K (j + 2)) P))
        = K.mul (K.mul (cN K 4) (pwR K Q 3)) (K.mul (cN K (j + 2)) (K.mul P (pwR K Q 3))) by lib_ring]
    exact O.le_trans _ _ _ s2 (by
      rw [show K.mul K.one (K.mul (cN K (j + 2)) (K.mul P (pwR K Q 3))) = K.mul (cN K (j + 2)) (K.mul P (pwR K Q 3)) by lib_ring]
      exact s3))
  rw [show K.mul (pwR K Q (6 + 4 * j)) (K.mul (cN K 4) (K.mul (cN K (j + 2)) P))
      = K.mul (K.mul (cN K (j + 2)) (K.mul P (pwR K Q (6 + 4 * j)))) (cN K 4) by lib_ring,
    show K.mul (K.mul (cN K 4) (cN K (j + 1))) (K.mul P (pwR K Q 3))
      = K.mul (K.mul (pwR K Q 3) (K.mul (cN K (j + 1)) P)) (cN K 4) by lib_ring] at t
  exact O.pos_cancel _ _ _ (SU2CharExp.cN_nn K O h1 4) (GridQ.cN_pos K O h1 h10 3) t

/-- **first ring** (every truncation): c₁² ≤ 4Q⁶ c₀² -/
theorem ring1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h4 : O.le (K.mul (cN K 4) (pwR K Q 3)) K.one) (L : Nat) :
    O.le (K.mul (C K (hH K Q) L 1) (C K (hH K Q) L 1))
      (K.mul (K.mul (cN K 4) (pwR K Q 6)) (K.mul (C K (hH K Q) L 0) (C K (hH K Q) L 0))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have q3 := AreaLower.pw_nn K O Q hQ0 h1 3
  have cl := c1_le K O h1 (hH K Q) hHn L
  -- S ≤ Q³ c₀
  have hs : O.le (sumN K (fun j => K.mul (hH K Q j) (hH K Q (j + 1))) L) (K.mul (pwR K Q 3) (C K (hH K Q) L 0)) := by
    rw [c0_eq, ← sumN_mul]
    apply sumN_mono K O; intro j
    have := O.mul_le_mul_right _ _ (hH K Q j) (hH_ratio3 K O h1 h10 Q hQ0 hQ1 h4 j) (hHn j)
    rw [K.mul_comm (hH K Q (j + 1)), show K.mul (K.mul (pwR K Q 3) (hH K Q j)) (hH K Q j)
      = K.mul (pwR K Q 3) (K.mul (hH K Q j) (hH K Q j)) by lib_ring] at this
    exact this
  have c1b : O.le (C K (hH K Q) L 1) (K.mul (K.mul (cN K 2) (pwR K Q 3)) (C K (hH K Q) L 0)) :=
    O.le_trans _ _ _ cl (by
      have := O.add_le_add _ _ _ _ hs hs
      rw [show K.add (K.mul (pwR K Q 3) (C K (hH K Q) L 0)) (K.mul (pwR K Q 3) (C K (hH K Q) L 0))
        = K.mul (K.mul (cN K 2) (pwR K Q 3)) (C K (hH K Q) L 0) by unfold cN; lib_ring] at this
      exact this)
  have sq := SecondRingAlg.sq_mono K O _ _ (SecondRingA1.C_nn K O h1 (hH K Q) hHn L 1) c1b
  rw [show K.mul (K.mul (K.mul (cN K 2) (pwR K Q 3)) (C K (hH K Q) L 0)) (K.mul (K.mul (cN K 2) (pwR K Q 3)) (C K (hH K Q) L 0))
      = K.mul (K.mul (cN K 4) (K.mul (pwR K Q 3) (pwR K Q 3))) (K.mul (C K (hH K Q) L 0) (C K (hH K Q) L 0)) by unfold cN; lib_ring,
    ← GKS.pwR_add] at sq
  exact sq

/-- **G48 chain**: A⁴ ≤ Q⁶ B⁴ (u(B·B)⁴ ≤ u(H)) for every truncation L + 2 and every M -/
theorem heat_chain (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h4 : O.le (K.mul (cN K 4) (pwR K Q 3)) K.one)
    (hq : O.le (K.add (K.mul (cN K 108) (pwR K Q 10)) (K.mul (cN K 384) (pwR K Q 4))) (cN K 64)) (L M : Nat) :
    O.le (K.mul (K.mul (SecondRingAlg2.A K (C K (hH K Q) (L + 2)) M) (SecondRingAlg2.A K (C K (hH K Q) (L + 2)) M))
        (K.mul (SecondRingAlg2.A K (C K (hH K Q) (L + 2)) M) (SecondRingAlg2.A K (C K (hH K Q) (L + 2)) M)))
      (K.mul (pwR K Q 6) (K.mul (K.mul (SecondRingAlg2.B K (C K (hH K Q) (L + 2)) M) (SecondRingAlg2.B K (C K (hH K Q) (L + 2)) M))
        (K.mul (SecondRingAlg2.B K (C K (hH K Q) (L + 2)) M) (SecondRingAlg2.B K (C K (hH K Q) (L + 2)) M)))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have q3 := AreaLower.pw_nn K O Q hQ0 h1 3
  -- 16 Q⁶ ≤ 1
  have h16 : O.le (K.mul (cN K 16) (pwR K Q 6)) K.one := by
    have sq := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) q3) h4
    rw [show K.mul (K.mul (cN K 4) (pwR K Q 3)) (K.mul (cN K 4) (pwR K Q 3)) = K.mul (cN K 16) (K.mul (pwR K Q 3) (pwR K Q 3)) by
      unfold cN; lib_ring, ← GKS.pwR_add, K.one_mul] at sq
    exact sq
  generalize hc : C K (hH K Q) (L + 2) = c
  have r2 := SecondRingHeat.heat_second_ring K O h1 h10 Q hQ0 hQ1 h16 hq L M
  have r1 := ring1 K O h1 h10 Q hQ0 hQ1 h4 (L + 2)
  rw [hc] at r1 r2
  generalize SecondRingAlg2.A K c M = a at r2 ⊢
  generalize SecondRingAlg2.B K c M = b at r2 ⊢
  have cn : ∀ n, O.le K.zero (c n) := fun n => hc ▸ SecondRingA1.C_nn K O h1 (hH K Q) hHn (L + 2) n
  have c0n : c 0 ≠ K.zero := fun e => by
    have := SecondRingHeat.c0_ge K O h1 Q hQ0 (L + 1)
    rw [hc, e] at this
    exact h10 (O.le_antisymm _ _ this h1)
  have l0 : O.le K.zero (K.mul (cN K 2) (K.mul (c 0) (K.mul a a))) := by
    -- a·a ≥ 0 in an ordered ring
    have aa : O.le K.zero (K.mul a a) := by
      cases O.le_total K.zero a with
      | inl h => exact O.mul_nonneg _ _ h h
      | inr h =>
        have hn : O.le K.zero (K.neg a) := by
          have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
          rw [show K.add a (K.neg a) = K.zero by lib_ring, show K.add K.zero (K.neg a) = K.neg a by lib_ring] at this; exact this
        have := O.mul_nonneg _ _ hn hn
        rw [show K.mul (K.neg a) (K.neg a) = K.mul a a by lib_ring] at this; exact this
    exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (O.mul_nonneg _ _ (cn 0) aa)
  -- square the second ring: 4c₀²a⁴ ≤ c₁²b⁴ ≤ 4Q⁶c₀²b⁴
  have sq := SecondRingAlg.sq_mono K O _ _ l0 r2
  have bb : O.le K.zero (K.mul (K.mul b b) (K.mul b b)) := by
    have : O.le K.zero (K.mul b b) := by
      cases O.le_total K.zero b with
      | inl h => exact O.mul_nonneg _ _ h h
      | inr h =>
        have hn : O.le K.zero (K.neg b) := by
          have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg b))
          rw [show K.add b (K.neg b) = K.zero by lib_ring, show K.add K.zero (K.neg b) = K.neg b by lib_ring] at this; exact this
        have := O.mul_nonneg _ _ hn hn
        rw [show K.mul (K.neg b) (K.neg b) = K.mul b b by lib_ring] at this; exact this
    exact O.mul_nonneg _ _ this this
  have r1b := O.mul_le_mul_right _ _ _ r1 bb
  rw [show K.mul (K.mul (c 1) (K.mul b b)) (K.mul (c 1) (K.mul b b))
      = K.mul (K.mul (c 1) (c 1)) (K.mul (K.mul b b) (K.mul b b)) by lib_ring] at sq
  have t := O.le_trans _ _ _ sq r1b
  rw [show K.mul (K.mul (cN K 2) (K.mul (c 0) (K.mul a a))) (K.mul (cN K 2) (K.mul (c 0) (K.mul a a)))
      = K.mul (K.mul (K.mul a a) (K.mul a a)) (K.mul (cN K 4) (K.mul (c 0) (c 0))) by unfold cN; lib_ring,
    show K.mul (K.mul (K.mul (cN K 4) (pwR K Q 6)) (K.mul (c 0) (c 0))) (K.mul (K.mul b b) (K.mul b b))
      = K.mul (K.mul (pwR K Q 6) (K.mul (K.mul b b) (K.mul b b))) (K.mul (cN K 4) (K.mul (c 0) (c 0))) by lib_ring] at t
  exact O.pos_cancel _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (O.mul_nonneg _ _ (cn 0) (cn 0)))
    (SecondRingAlg.mul_ne K O _ _ (SU2CharExp.cN_nn K O h1 4) (GridQ.cN_pos K O h1 h10 3)
      (SecondRingAlg.mul_ne K O _ _ (cn 0) c0n c0n)) t

end SecondRingChain

#print axioms SecondRingChain.hH_ratio3
#print axioms SecondRingChain.ring1
#print axioms SecondRingChain.heat_chain
