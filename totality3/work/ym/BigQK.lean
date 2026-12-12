/-
  ym/BigQK — T45, G44g (integer-parameter cells): for 1−Q = δ with 4K·δ ≤ 1 ≤ (4K+1)·δ, K ≥ 15, the hypotheses of
  Bern.big_q3 hold (J = K, x = ½, r = (4K+1)·2(n+1), any truncation n ≥ 4K). Part 1: margin identity, halving, x = ½.
  Lean 4 core only, no axioms.
-/
import ym.BigK

namespace BigQK

open YMChain LinkIntegral SU2Char TripleCoef

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- m′·(1+Q) = 1 − Q -/
theorem margin_eq (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) :
    K.mul (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)) (K.add K.one Q) = K.add K.one (K.neg Q) := by
  have i := F.mul_inv _ (Lambert.pos_ne K O h10 h1 Q hQ0)
  rw [show K.mul (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)) (K.add K.one Q)
      = K.add (K.add (K.mul (K.add K.one Q) (F.inv (K.add K.one Q))) (K.mul (K.add K.one Q) (F.inv (K.add K.one Q)))) (K.neg (K.add K.one Q)) by lib_ring, i]
  lib_ring

/-- halving: if m·δ ≥ 1 then Q^m ≤ ½ -/
theorem halve (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q h : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hh : K.add h h = K.one) (m : Nat) (hm : O.le K.one (K.mul (cN K m) (K.add K.one (K.neg Q)))) : O.le (pwR K Q m) h := by
  have d0 := QBinomBd.one_sub_nn K O _ hQ1
  have qd : O.le (K.mul Q (K.add K.one (K.add K.one (K.neg Q)))) K.one := by
    have := AltSum.sub_le K O K.one _ (QuatUnit.sq_nn K O (K.add K.one (K.neg Q)))
    rw [show K.add K.one (K.neg (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)))) = K.mul Q (K.add K.one (K.add K.one (K.neg Q))) by lib_ring] at this
    exact this
  have b := Bern.bern K O h1 Q _ hQ0 d0 qd m
  have p0 := AreaLower.pw_nn K O Q hQ0 h1 m
  have s := O.mul_le_mul_right _ _ _ (O.add_le_add _ _ _ _ (O.le_refl K.one) hm) p0
  rw [K.mul_comm (K.add K.one K.one) (pwR K Q m), K.mul_comm (K.add K.one (K.mul (cN K m) (K.add K.one (K.neg Q)))) (pwR K Q m)] at s
  have two : O.le (K.mul (pwR K Q m) (K.add K.one K.one)) K.one := O.le_trans _ _ _ s b
  have t0 : O.le K.zero (K.add K.one K.one) := Lambert.one_pos K O h1 _ h1
  have tne : K.add K.one K.one ≠ K.zero := Lambert.pos_ne K O h10 h1 _ h1
  apply GridQ.cancel K O F (K.add K.one K.one) _ _ t0 tne
  rw [show K.mul (K.add K.one K.one) h = K.add h h by lib_ring, hh, K.mul_comm]; exact two

/-- x = ½ works for J = K: ½ ≤ Q^{2k+1} for k < K when 4K·δ ≤ 1 -/
theorem half_le_a (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q h : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hh : K.add h h = K.one) (Kk : Nat) (hK1 : O.le (K.mul (cN K (4 * Kk)) (K.add K.one (K.neg Q))) K.one) :
    ∀ k, k < Kk → O.le h (aQ K Q k) := by
  intro k hk
  have bl := Bern.bern_lo K O h1 Q hQ0 hQ1 (2 * Kk)
  obtain ⟨d, hd⟩ := Nat.le.dest hk
  have pa : O.le (pwR K Q (2 * Kk)) (aQ K Q k) := by
    unfold aQ; rw [show 2 * Kk = (2 * k + 1) + (2 * d + 1) by rw [← hd]; lib_nat]; exact SmallQ.pw_anti K O h1 Q hQ0 hQ1 _ _
  refine O.le_trans _ _ _ ?_ (O.le_trans _ _ _ bl pa)
  -- h ≤ 1 − 2K δ  ⇐  2·(2Kδ) ≤ 1 = 2h
  have t0 : O.le K.zero (K.add K.one K.one) := Lambert.one_pos K O h1 _ h1
  have tne : K.add K.one K.one ≠ K.zero := Lambert.pos_ne K O h10 h1 _ h1
  have c4 : cN K (4 * Kk) = K.mul (K.add K.one K.one) (cN K (2 * Kk)) := by
    rw [show 4 * Kk = 2 * (2 * Kk) by lib_nat, SU2CharExp.cN_mul, show (2 : Nat) = 1 + 1 from rfl, cN_add, SU2CharExp.cN_one]
  rw [c4] at hK1
  have hx : O.le (K.mul (cN K (2 * Kk)) (K.add K.one (K.neg Q))) h := by
    apply GridQ.cancel K O F (K.add K.one K.one) _ _ t0 tne
    rw [show K.mul (K.add K.one K.one) h = K.add h h by lib_ring, hh, show K.mul (K.add K.one K.one) (K.mul (cN K (2 * Kk)) (K.add K.one (K.neg Q)))
      = K.mul (K.mul (K.add K.one K.one) (cN K (2 * Kk))) (K.add K.one (K.neg Q)) by lib_ring]; exact hK1
  have := O.add_le_add _ _ _ _ hx (O.le_refl (K.add h (K.neg (K.mul (cN K (2 * Kk)) (K.add K.one (K.neg Q))))))
  rw [show K.add (K.mul (cN K (2 * Kk)) (K.add K.one (K.neg Q))) (K.add h (K.neg (K.mul (cN K (2 * Kk)) (K.add K.one (K.neg Q))))) = h by lib_ring,
    show K.add h (K.add h (K.neg (K.mul (cN K (2 * Kk)) (K.add K.one (K.neg Q))))) = K.add (K.add h h) (K.neg (K.mul (cN K (2 * Kk)) (K.add K.one (K.neg Q)))) by lib_ring, hh] at this
  exact this

theorem pow4 : ∀ k, 4 ^ k = 2 ^ (k + k)
  | 0 => rfl
  | k + 1 => by
    rw [show k + 1 + (k + 1) = (k + k) + 2 by lib_nat]
    show 4 ^ k * 4 = 2 ^ (k + k) * 2 * 2
    rw [pow4 k]; generalize 2 ^ (k + k) = x; lib_nat

/-- **θ₄ hypothesis of big_q3 on the cell K** -/
theorem hP_K (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q h : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (b : Nat)
    (hK2 : O.le K.one (K.mul (cN K (4 * (b + 15) + 1)) (K.add K.one (K.neg Q)))) :
    O.le (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (pwR K (K.add K.one (K.neg h)) ((b + 15) + (b + 15)))
        (K.add (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.add K.one (K.neg (K.mul Q Q))))
          (K.mul (K.add K.one K.one) (K.add K.one K.one)))))
      (K.mul (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one))
        (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.add K.one (K.neg (K.mul Q Q))))) := by
  have e1h : K.add K.one (K.neg h) = h := by rw [← hh]; lib_ring
  rw [e1h]
  -- RHS = δ⁴
  have me := margin_eq K O F h1 h10 Q hQ0
  have rhs : K.mul (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one))
      (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.add K.one (K.neg (K.mul Q Q))))
      = K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) := by
    rw [show K.add K.one (K.neg (K.mul Q Q)) = K.mul (K.add K.one (K.neg Q)) (K.add K.one Q) by lib_ring,
      show K.mul (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one))
        (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul (K.add K.one (K.neg Q)) (K.add K.one Q)))
        = K.mul (K.mul (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)) (K.add K.one Q))
          (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.add K.one (K.neg Q))) by lib_ring, me]
    lib_ring
  rw [rhs]
  have d0 := QBinomBd.one_sub_nn K O _ hQ1
  have d1 := QBinomBd.one_sub_le K O _ hQ0
  have q2 : O.le K.zero (K.mul Q Q) := O.mul_nonneg _ _ hQ0 hQ0
  have E1 := QBinomBd.one_sub_le K O _ q2
  have E0 : O.le K.zero (K.add K.one (K.neg (K.mul Q Q))) := by
    rw [show K.add K.one (K.neg (K.mul Q Q)) = K.mul (K.add K.one (K.neg Q)) (K.add K.one Q) by lib_ring]
    exact O.mul_nonneg _ _ d0 (Lambert.one_pos K O h1 Q hQ0)
  generalize K.add K.one (K.neg (K.mul Q Q)) = E at E0 E1 ⊢
  generalize K.add K.one (K.neg Q) = d at d0 d1 hK2 ⊢
  -- constants as casts
  have c3 : K.add (K.add K.one K.one) K.one = cN K 3 := by show _ = K.add K.one (K.add K.one (K.add K.one K.zero)); lib_ring
  have c4 : K.mul (K.add K.one K.one) (K.add K.one K.one) = cN K 4 := by
    show _ = K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))); lib_ring
  rw [c3, c4]
  -- H = h^{2K}, cN(4^K)·H = 1
  have tp := SmallQ.two_pow_h K h hh ((b + 15) + (b + 15))
  have H0 := AreaLower.pw_nn K O h h0 h1 ((b + 15) + (b + 15))
  generalize pwR K h ((b + 15) + (b + 15)) = H at tp H0 ⊢
  -- (4K+1)^4 δ^4 ≥ 1
  have hm4 := SU2Strong4D.pw_mono K O h1 K.one _ h1 hK2 4
  rw [SU2Strong4D.pw_one, HeatDec.pw_mul_pw, GridCell.cN_pow] at hm4
  have nat := BigK.n1 b
  have cn := SU2CharExp.cN_mono K O h1 _ _ nat
  rw [SU2CharExp.cN_mul] at cn
  have X4 : (4 * (b + 15) + 1) ^ 4 = (4 * (b + 15) + 1) * (4 * (b + 15) + 1) * (4 * (b + 15) + 1) * (4 * (b + 15) + 1) := by
    show 1 * _ * _ * _ * _ = _; rw [Nat.one_mul]
  rw [X4] at hm4
  generalize cN K ((4 * (b + 15) + 1) * (4 * (b + 15) + 1) * (4 * (b + 15) + 1) * (4 * (b + 15) + 1)) = X at hm4 cn
  have dd0 : O.le K.zero (K.mul d d) := O.mul_nonneg _ _ d0 d0
  have dd1 : O.le (K.mul d d) K.one := by have := O.mul_le_mul_right _ _ _ d1 d0; rw [K.one_mul] at this; exact O.le_trans _ _ _ this d1
  have DE1 : O.le (K.mul (K.mul d d) E) K.one := by have := O.mul_le_mul_right _ _ _ dd1 E0; rw [K.one_mul] at this; exact O.le_trans _ _ _ this E1
  have d4 : pwR K d 4 = K.mul (K.mul d d) (K.mul d d) := by show K.mul (K.mul (K.mul (K.mul K.one d) d) d) d = _; lib_ring
  rw [d4] at hm4
  -- chain
  have s1 : O.le (K.mul (cN K 3) (K.mul H (K.add (K.mul (K.mul d d) E) (cN K 4)))) (K.mul (cN K 30) H) := by
    have a := O.add_le_add _ _ _ _ DE1 (O.le_refl (cN K 4))
    have b5 := O.mul_le_mul_right _ _ _ a (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) H0)
    have c15 : O.le (K.mul (K.add K.one (cN K 4)) (K.mul (cN K 3) H)) (K.mul (cN K 30) H) := by
      rw [show K.add K.one (cN K 4) = cN K 5 by rw [show (5 : Nat) = 1 + 4 from rfl, cN_add, SU2CharExp.cN_one],
        show K.mul (cN K 5) (K.mul (cN K 3) H) = K.mul (K.mul (cN K 5) (cN K 3)) H by lib_ring, ← SU2CharExp.cN_mul]
      exact O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 15 30 (by decide)) H0
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ b5 c15)
    lib_ring
  have s2 := O.mul_le_mul_right _ _ _ hm4 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 30) H0)
  rw [K.one_mul] at s2
  have s3 := O.mul_le_mul_right _ _ _ cn (O.mul_nonneg _ _ H0 (O.mul_nonneg _ _ dd0 dd0))
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s3 (TripleE.le_of_eq' K O _ _ ?_))))
  · lib_ring
  · rw [show K.mul (cN K (4 ^ (b + 15))) (K.mul H (K.mul (K.mul d d) (K.mul d d))) = K.mul (K.mul (cN K (2 ^ ((b + 15) + (b + 15)))) H) (K.mul (K.mul d d) (K.mul d d)) by rw [pow4]; lib_ring, tp]
    lib_ring

/-- Q^M ≤ ½ for M ≥ 4K+1 -/
theorem qM (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q h : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hh : K.add h h = K.one) (Kk M : Nat) (hM : 4 * Kk + 1 ≤ M)
    (hK2 : O.le K.one (K.mul (cN K (4 * Kk + 1)) (K.add K.one (K.neg Q)))) : O.le (pwR K Q M) h := by
  obtain ⟨e, he⟩ := Nat.le.dest hM
  rw [← he]
  exact O.le_trans _ _ _ (SmallQ.pw_anti K O h1 Q hQ0 hQ1 _ _) (halve K O F h1 h10 Q h hQ0 hQ1 hh _ hK2)

/-- **CondP on the cell** (n+1 ≥ 4K+1) -/
theorem condP_K (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q h : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hh : K.add h h = K.one) (h0 : O.le K.zero h) (Kk n : Nat) (hM : 4 * Kk + 1 ≤ n + 1)
    (hK2 : O.le K.one (K.mul (cN K (4 * Kk + 1)) (K.add K.one (K.neg Q)))) : TripleH.CondP K O Q n := by
  unfold TripleH.CondP
  have q := qM K O F h1 h10 Q h hQ0 hQ1 hh Kk (n + 1) hM hK2
  -- Q^{8n+12} ≤ Q^{8(n+1)} = (Q^{n+1})^8 ≤ h^8
  have a1 : O.le (pwR K Q (8 * n + 12)) (pwR K Q ((n + 1) * 8)) := by
    rw [show 8 * n + 12 = (n + 1) * 8 + 4 by lib_nat]; exact SmallQ.pw_anti K O h1 Q hQ0 hQ1 _ _
  rw [← Migdal.pw_pw] at a1
  have a2 := SU2Strong4D.pw_mono K O h1 _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) q 8
  have a := O.le_trans _ _ _ a1 a2
  have tp := SmallQ.two_pow_h K h hh 8
  have nat : 2 * ((n + 2) * (n + 2)) ≤ 2 ^ 8 * ((n + 1) * (n + 1)) := by
    have e1 : 2 * ((n + 2) * (n + 2)) ≤ 8 * ((n + 1) * (n + 1)) := Nat.le.intro (k := 6 * (n * n) + 8 * n) (by lib_nat)
    exact Nat.le_trans e1 (Nat.mul_le_mul_right _ (by decide))
  have c := SU2CharExp.cN_mono K O h1 _ _ nat
  rw [SU2CharExp.cN_mul K (2 ^ 8)] at c
  have s1 := O.mul_le_mul_right _ _ _ a (SU2CharExp.cN_nn K O h1 (2 * ((n + 2) * (n + 2))))
  have s2 := O.mul_le_mul_right _ _ _ c (AreaLower.pw_nn K O h h0 h1 8)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_))))
  · lib_ring
  · lib_ring
  · rw [show K.mul (K.mul (cN K (2 ^ 8)) (cN K ((n + 1) * (n + 1)))) (pwR K h 8)
        = K.mul (cN K ((n + 1) * (n + 1))) (K.mul (cN K (2 ^ 8)) (pwR K h 8)) by lib_ring, tp]; lib_ring

theorem pow16 : ∀ k, 16 ^ k = 2 ^ (4 * k)
  | 0 => rfl
  | k + 1 => by
    rw [show 4 * (k + 1) = 4 * k + 4 by lib_nat]
    show 16 ^ k * 16 = 2 ^ (4 * k) * 2 * 2 * 2 * 2
    rw [pow16 k]; generalize 2 ^ (4 * k) = x; lib_nat

theorem c12 : K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one)) = cN K 12 := by
  rw [show (12 : Nat) = 3 * 4 from rfl, SU2CharExp.cN_mul]
  show _ = K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))
  lib_ring

/-- **tail hypothesis of big_q3 on the cell** (M = n+1 ≥ 4K+1) -/
theorem hC_K (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q h : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hh : K.add h h = K.one) (h0 : O.le K.zero h) (Kk a : Nat) (hM : 4 * Kk + 1 ≤ a + 4)
    (hK2 : O.le K.one (K.mul (cN K (4 * Kk + 1)) (K.add K.one (K.neg Q)))) :
    O.le (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.add (SmallQ.tP K Q (a + 3)) (SmallQ.tP K Q (a + 3))))
      (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)) := by
  rw [c12]
  have q := qM K O F h1 h10 Q h hQ0 hQ1 hh Kk (a + 4) hM hK2
  -- tP(a+3) ≤ cN(4M²)·h^{4M}
  have tq : O.le (SmallQ.tP K Q (a + 3)) (K.mul (cN K (4 * ((a + 4) * (a + 4)))) (pwR K h (4 * (a + 4)))) := by
    unfold SmallQ.tP
    have e1 : O.le (pwR K Q (4 * ((a + 3 + 1) * (a + 3 + 1)) + 2)) (pwR K Q ((a + 4) * (4 * (a + 4)))) := by
      rw [show 4 * ((a + 3 + 1) * (a + 3 + 1)) + 2 = (a + 4) * (4 * (a + 4)) + 2 by lib_nat]; exact SmallQ.pw_anti K O h1 Q hQ0 hQ1 _ _
    rw [← Migdal.pw_pw] at e1
    have e2 := SU2Strong4D.pw_mono K O h1 _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) q (4 * (a + 4))
    have := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ e1 e2) (SU2CharExp.cN_nn K O h1 (4 * ((a + 3 + 1) * (a + 3 + 1))))
    rw [K.mul_comm, K.mul_comm (pwR K h _)] at this
    rw [show a + 3 + 1 = a + 4 from rfl] at this; exact this
  -- the exponential: cN(16^M)·h^{4M} = 1 and 384 M³ ≤ 16^M
  have tp := SmallQ.two_pow_h K h hh (4 * (a + 4))
  rw [← pow16] at tp
  have nat := BigK.n4 a
  have cn := SU2CharExp.cN_mono K O h1 _ _ nat
  have H0 := AreaLower.pw_nn K O h h0 h1 (4 * (a + 4))
  generalize pwR K h (4 * (a + 4)) = H at tq tp H0
  -- margin
  have me := margin_eq K O F h1 h10 Q hQ0
  have Mδ : O.le K.one (K.mul (cN K (a + 4)) (K.add K.one (K.neg Q))) := by
    have := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ hM) (QBinomBd.one_sub_nn K O _ hQ1)
    exact O.le_trans _ _ _ hK2 this
  have oq0 := Lambert.one_pos K O h1 Q hQ0
  have oqne := Lambert.pos_ne K O h10 h1 Q hQ0
  have M0 := SU2CharExp.cN_nn K O h1 (a + 4)
  have Mne : cN K (a + 4) ≠ K.zero := by
    rw [show a + 4 = (a + 3) + 1 from rfl]; exact GridQ.cN_pos K O h1 h10 _
  apply GridQ.cancel K O F (K.mul (K.add K.one Q) (cN K (a + 4))) _ _ (O.mul_nonneg _ _ oq0 M0)
    (fun e => Mne (O.pos_mul_eq_zero _ _ oq0 oqne e))
  -- RHS ≥ 1
  have rhs : K.mul (K.mul (K.add K.one Q) (cN K (a + 4))) (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one))
      = K.mul (cN K (a + 4)) (K.add K.one (K.neg Q)) := by
    rw [← me]; lib_ring
  rw [rhs]
  refine O.le_trans _ _ _ ?_ Mδ
  -- LHS ≤ 2·M·12·2·4M²·H = 192 M³ H ≤ 384 M³ H ≤ 16^M H = 1
  have tP0 := SmallQ.tP_nn K O h1 Q hQ0 (a + 3)
  have oq2 : O.le (K.add K.one Q) (K.add K.one K.one) := O.add_le_add _ _ _ _ (O.le_refl _) hQ1
  generalize SmallQ.tP K Q (a + 3) = T at tq tP0
  have s1 := O.mul_le_mul_right _ _ _ oq2 (O.mul_nonneg _ _ M0 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 12)
    (by have := O.add_le_add _ _ _ _ tP0 tP0; rw [K.zero_add] at this; exact this)))
  have s2 := O.mul_le_mul_right _ _ _ tq (O.mul_nonneg _ _ (O.mul_nonneg _ _ (Lambert.one_pos K O h1 _ h1) M0) (SU2CharExp.cN_nn K O h1 24))
  have s3 : O.le (K.mul (cN K 192) (K.mul (cN K ((a + 4) * ((a + 4) * (a + 4)))) H)) (K.mul (cN K (384 * ((a + 4) * (a + 4) * (a + 4)))) H) := by
    rw [SU2CharExp.cN_mul K 384, show K.mul (cN K 192) (K.mul (cN K ((a + 4) * ((a + 4) * (a + 4)))) H) = K.mul (K.mul (cN K 192) (cN K ((a + 4) * ((a + 4) * (a + 4))))) H by lib_ring,
      show (a + 4) * ((a + 4) * (a + 4)) = (a + 4) * (a + 4) * (a + 4) by lib_nat]
    exact O.mul_le_mul_right _ _ _ (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 192 384 (by decide)) (SU2CharExp.cN_nn K O h1 _)) H0
  have s4 := O.mul_le_mul_right _ _ _ cn H0
  rw [tp] at s4
  have c2 : K.add K.one K.one = cN K 2 := by show _ = K.add K.one (K.add K.one K.zero); lib_ring
  have eqA : K.mul (K.mul (K.add K.one Q) (cN K (a + 4))) (K.mul (cN K 12) (K.add T T))
      = K.mul (K.add K.one Q) (K.mul (cN K (a + 4)) (K.mul (cN K 12) (K.add T T))) := by lib_ring
  have eqB : K.mul (K.add K.one K.one) (K.mul (cN K (a + 4)) (K.mul (cN K 12) (K.add T T)))
      = K.mul T (K.mul (K.mul (K.add K.one K.one) (cN K (a + 4))) (cN K 24)) := by
    rw [show (24 : Nat) = 12 + 12 from rfl, cN_add K 12 12]; lib_ring
  have eqC : K.mul (K.mul (cN K (4 * ((a + 4) * (a + 4)))) H) (K.mul (K.mul (K.add K.one K.one) (cN K (a + 4))) (cN K 24))
      = K.mul (cN K 192) (K.mul (cN K ((a + 4) * ((a + 4) * (a + 4)))) H) := by
    rw [c2, SU2CharExp.cN_mul K 4, SU2CharExp.cN_mul K (a + 4) ((a + 4) * (a + 4)), SU2CharExp.cN_mul K (a + 4) (a + 4),
      show (192 : Nat) = 2 * 24 * 4 from rfl, SU2CharExp.cN_mul K (2 * 24), SU2CharExp.cN_mul K 2]
    lib_ring
  rw [eqA]
  refine O.le_trans _ _ _ s1 ?_
  rw [eqB]
  refine O.le_trans _ _ _ s2 ?_
  rw [eqC]
  exact O.le_trans _ _ _ s3 s4

theorem big_aux (M P : Nat) (hM : 1 ≤ M) (h : 384 * (M * M * M) ≤ P) : 192 * (M * (M * M * M * M)) ≤ P * P := by
  have e : M * (M * M * M * M) = M * M * M * (M * M) := by lib_nat
  rw [e]
  have m2 : M * M ≤ 384 * (M * M * M) := by
    have : M * M * 1 ≤ M * M * M := Nat.mul_le_mul_left _ hM
    rw [Nat.mul_one] at this
    exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (by decide))
  have p2 : M * M ≤ P := Nat.le_trans m2 h
  calc 192 * (M * M * M * (M * M)) ≤ 384 * (M * M * M * (M * M)) := Nat.mul_le_mul_right _ (by decide)
    _ = 384 * (M * M * M) * (M * M) := BigK.massoc _ _ _
    _ ≤ P * (M * M) := Nat.mul_le_mul_right _ h
    _ ≤ P * P := Nat.mul_le_mul_left _ p2

theorem poly_aux (n : Nat) : n * ((2 * n + 1) * (4 * (n * (n + 1)))) ≤ 8 * ((n + 1) * (n + 1) * (n + 1) * (n + 1)) := by
  have l1 : n ≤ n + 1 := Nat.le_succ _
  have l2 : 2 * n + 1 ≤ 2 * (n + 1) := Nat.le.intro (k := 1) (by lib_nat)
  have := Nat.mul_le_mul l1 (Nat.mul_le_mul l2 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul l1 (Nat.le_refl (n + 1)))))
  refine Nat.le_trans this (Nat.le_of_eq ?_)
  generalize n + 1 = M; lib_nat

theorem pow_dbl (c : Nat) : ∀ m, c ^ (m + m) = c ^ m * c ^ m
  | 0 => rfl
  | m + 1 => by
    rw [show m + 1 + (m + 1) = (m + m) + 1 + 1 by lib_nat]
    show c ^ (m + m) * c * c = c ^ m * c * (c ^ m * c)
    rw [pow_dbl c m]; generalize c ^ m = x; lib_nat

/-- **weight hypothesis of big_q3 on the cell** (n = a+3, r = (4K+1)·2(a+4)) -/
theorem hB_K (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q h : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hh : K.add h h = K.one) (h0 : O.le K.zero h) (Kk a : Nat) (hM : 4 * Kk + 1 ≤ a + 4)
    (hK2 : O.le K.one (K.mul (cN K (4 * Kk + 1)) (K.add K.one (K.neg Q)))) :
    O.le (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.mul (pwR K (K.mul Q Q) (2 * ((4 * Kk + 1) * (2 * (a + 4))))) (cN K ((a + 3) * ((2 * (a + 3) + 1) * (4 * ((a + 3) * (a + 3 + 1))))))))
      (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)) := by
  rw [c12, TripleCoef.pw2]
  -- Q^{4r} ≤ h^{8M}
  have q := halve K O F h1 h10 Q h hQ0 hQ1 hh _ hK2
  have e1 : pwR K Q (2 * ((4 * Kk + 1) * (2 * (a + 4))) + 2 * ((4 * Kk + 1) * (2 * (a + 4))))
      = pwR K (pwR K Q (4 * Kk + 1)) (8 * (a + 4)) := by
    rw [Migdal.pw_pw]; congr 1; lib_nat
  rw [e1]
  have qh := SU2Strong4D.pw_mono K O h1 _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) q (8 * (a + 4))
  -- polynomial ≤ 8 M⁴
  have poly := poly_aux (a + 3)
  have cp := SU2CharExp.cN_mono K O h1 _ _ poly
  -- exponential: cN(16^{2M}) h^{8M} = 1, 192 M⁵ ≤ 16^{2M}
  have tp := SmallQ.two_pow_h K h hh (4 * ((a + 4) + (a + 4)))
  rw [← pow16, pow_dbl, show 4 * ((a + 4) + (a + 4)) = 8 * (a + 4) by lib_nat] at tp
  have n4 := BigK.n4 a
  have big : 192 * ((a + 4) * ((a + 4) * (a + 4) * (a + 4) * (a + 4))) ≤ 16 ^ (a + 4) * 16 ^ (a + 4) := by
    exact big_aux (a + 4) (16 ^ (a + 4)) (Nat.le.intro (k := a + 3) (by lib_nat)) n4
  rw [show a + 3 + 1 = a + 4 from rfl] at cp
  have cb := SU2CharExp.cN_mono K O h1 _ _ big
  have H0 := AreaLower.pw_nn K O h h0 h1 (8 * (a + 4))
  have X0 := AreaLower.pw_nn K O (pwR K Q (4 * Kk + 1)) (AreaLower.pw_nn K O Q hQ0 h1 _) h1 (8 * (a + 4))
  generalize pwR K h (8 * (a + 4)) = H at qh tp H0
  generalize pwR K (pwR K Q (4 * Kk + 1)) (8 * (a + 4)) = X at qh X0 ⊢
  have Pn0 := SU2CharExp.cN_nn K O h1 ((a + 3) * ((2 * (a + 3) + 1) * (4 * ((a + 3) * (a + 3 + 1)))))
  generalize cN K ((a + 3) * ((2 * (a + 3) + 1) * (4 * ((a + 3) * (a + 3 + 1))))) = Pn at cp Pn0 ⊢
  -- margin side
  have me := margin_eq K O F h1 h10 Q hQ0
  have Mδ : O.le K.one (K.mul (cN K (a + 4)) (K.add K.one (K.neg Q))) := by
    have := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ hM) (QBinomBd.one_sub_nn K O _ hQ1)
    exact O.le_trans _ _ _ hK2 this
  have oq0 := Lambert.one_pos K O h1 Q hQ0
  have oqne := Lambert.pos_ne K O h10 h1 Q hQ0
  have M0 := SU2CharExp.cN_nn K O h1 (a + 4)
  have Mne : cN K (a + 4) ≠ K.zero := by rw [show a + 4 = (a + 3) + 1 from rfl]; exact GridQ.cN_pos K O h1 h10 _
  apply GridQ.cancel K O F (K.mul (K.add K.one Q) (cN K (a + 4))) _ _ (O.mul_nonneg _ _ oq0 M0)
    (fun e => Mne (O.pos_mul_eq_zero _ _ oq0 oqne e))
  rw [show K.mul (K.mul (K.add K.one Q) (cN K (a + 4))) (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one))
      = K.mul (cN K (a + 4)) (K.add K.one (K.neg Q)) by rw [← me]; lib_ring]
  refine O.le_trans _ _ _ ?_ Mδ
  have oq2 : O.le (K.add K.one Q) (K.add K.one K.one) := O.add_le_add _ _ _ _ (O.le_refl _) hQ1
  have c120 := SU2CharExp.cN_nn K O h1 12
  -- (1+Q) M 12 X Pn ≤ 2 M 12 H Pn ≤ 2 M 12 H cN(8M⁴) = cN(192 M⁵) H ≤ cN(16^M 16^M) H = 1
  have s1 := O.mul_le_mul_right _ _ _ oq2 (O.mul_nonneg _ _ M0 (O.mul_nonneg _ _ c120 (O.mul_nonneg _ _ X0 Pn0)))
  have s2 := O.mul_le_mul_right _ _ _ qh (O.mul_nonneg _ _ (O.mul_nonneg _ _ (Lambert.one_pos K O h1 _ h1) M0) (O.mul_nonneg _ _ c120 Pn0))
  have s3 := O.mul_le_mul_right _ _ _ cp (O.mul_nonneg _ _ (O.mul_nonneg _ _ (Lambert.one_pos K O h1 _ h1) M0) (O.mul_nonneg _ _ c120 H0))
  have s4 := O.mul_le_mul_right _ _ _ cb H0
  rw [tp] at s4
  have c2 : K.add K.one K.one = cN K 2 := by show _ = K.add K.one (K.add K.one K.zero); lib_ring
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s3 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) s4))))))
  · lib_ring
  · lib_ring
  · lib_ring
  · rw [c2, SU2CharExp.cN_mul K 192, SU2CharExp.cN_mul K 8, SU2CharExp.cN_mul K (a + 4) ((a + 4) * (a + 4) * (a + 4) * (a + 4)),
      show (192 : Nat) = 2 * 12 * 8 from rfl, SU2CharExp.cN_mul K (2 * 12), SU2CharExp.cN_mul K 2]
    lib_ring

/-- **G44, large-Q side on every cell K ≥ 15**: if 4K·(1−Q) ≤ 1 ≤ (4K+1)·(1−Q) and the truncation n satisfies
    n + 1 ≥ 4K + 1, then one heat bond move gives s_eff ≥ s/2: Σ_{m<n} tN(m) ≤ Σ_{m<n} tP(m). -/
theorem big_K (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hQ : Q ≠ K.zero) (hQne : Q ≠ K.one) (hqne : K.mul Q Q ≠ K.one) (b a : Nat)
    (hM : 4 * (b + 15) + 1 ≤ a + 4)
    (hK1 : O.le (K.mul (cN K (4 * (b + 15))) (K.add K.one (K.neg Q))) K.one)
    (hK2 : O.le K.one (K.mul (cN K (4 * (b + 15) + 1)) (K.add K.one (K.neg Q)))) :
    O.le (SmallQ.sumF K (SmallQ.tN K Q) 0 (a + 3)) (SmallQ.sumF K (SmallQ.tP K Q) 0 (a + 3)) := by
  have two0 : O.le K.zero (K.add K.one K.one) := Lambert.one_pos K O h1 _ h1
  have twone : K.add K.one K.one ≠ K.zero := Lambert.pos_ne K O h10 h1 _ h1
  have hh : K.add (F.inv (K.add K.one K.one)) (F.inv (K.add K.one K.one)) = K.one := by
    rw [show K.add (F.inv (K.add K.one K.one)) (F.inv (K.add K.one K.one)) = K.mul (K.add K.one K.one) (F.inv (K.add K.one K.one)) by lib_ring]
    exact F.mul_inv _ twone
  have h0 := F.inv_pos _ two0 twone
  generalize F.inv (K.add K.one K.one) = h at hh h0
  have l1 : ∀ x : Nat, x ≤ 4 * x + 1 := fun x => Nat.le.intro (k := 3 * x + 1) (by lib_nat)
  have l2 : ∀ a R : Nat, a + 4 ≤ 2 * (a + 3 + R) + 1 := fun a R => Nat.le.intro (k := a + 2 * R + 3) (by lib_nat)
  have hJ : b + 15 ≤ 2 * (a + 3 + (4 * (b + 15) + 1) * (2 * (a + 4))) + 1 :=
    Nat.le_trans (Nat.le_trans (l1 (b + 15)) hM) (l2 a _)
  obtain ⟨j, hj⟩ := Nat.le.dest hJ
  exact Bern.big_q3 K O F h1 h10 Q h hQ0 hQ1 hQ hQne hqne h0 (a + 3) ((4 * (b + 15) + 1) * (2 * (a + 4))) (b + 15) j hj.symm
    (half_le_a K O F h1 h10 Q h hQ0 hQ1 hh (b + 15) hK1)
    (condP_K K O F h1 h10 Q h hQ0 hQ1 hh h0 (b + 15) (a + 3) hM hK2)
    (hP_K K O F h1 h10 Q h hQ0 hQ1 hh h0 b hK2)
    (hB_K K O F h1 h10 Q h hQ0 hQ1 hh h0 (b + 15) a hM hK2)
    (hC_K K O F h1 h10 Q h hQ0 hQ1 hh h0 (b + 15) a hM hK2)

end BigQK

#print axioms BigQK.margin_eq
#print axioms BigQK.halve
#print axioms BigQK.half_le_a
#print axioms BigQK.hP_K
#print axioms BigQK.condP_K
#print axioms BigQK.hC_K
#print axioms BigQK.hB_K
#print axioms BigQK.big_K
