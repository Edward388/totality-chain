/-
  ym/HeatLR7 — T45, G56/G60 (b) raised: the heat-product LR comparison of HeatLRUpperK in the forms used by the
  ladder, now for 0 < Q, 10Q ≤ 7 (was 2Q ≤ 1), at every truncation L ≥ n + 2:
    c_eq       cgc(hl Q L, hl Q L, n) = C(hH Q, L, n)
    upper7     (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L)          (HeatLRPair / HeatLRPairO, 4q² cancelled)
    lr_upper7  LRat (C(hH Q, L)) K_Q n,  K_Q(n) = (n+1) Q^{n(n+2)}
  Lean 4 core only, no axioms.
-/
import ym.HeatLRPairO
import ym.HeatLRUpperK
import ym.SecondRingStep

namespace HeatLR7

open YMChain LinkIntegral SU2Char HeatR MigdalCone SecondRingC1

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_sq (Q : R) (m : Nat) : pwR K (K.mul Q Q) m = pwR K Q (m + m) := by
  rw [GKS2.pwR_mul K, GKS.pwR_add K]

theorem c_eq (Q : R) (L n : Nat) : cgc K (hl K Q L) (hl K Q L) n = C K (hH K Q) L n := by
  rw [SecondRingStep.cgc_eq K, len_hl K]
  unfold C
  apply SecondRing.sumN_ext_lt K _ _ L
  intro j hj
  apply SecondRing.sumN_ext_lt K _ _ L
  intro k hk
  rw [co_hl K Q L j hj, co_hl K Q L k hk]
  unfold Hh hH
  rw [pw_sq K Q (j * (j + 2)), pw_sq K Q (k * (k + 2))]

theorem parity : ∀ n : Nat, ∃ p, n = 2 * p ∨ n = 2 * p + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => by
    obtain ⟨p, h | h⟩ := parity n
    · exact ⟨p, Or.inr (by rw [h])⟩
    · exact ⟨p + 1, Or.inl (by rw [h]; lib_nat)⟩

theorem nz_mul (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (ha0 : a ≠ K.zero) (hb0 : b ≠ K.zero) :
    K.mul a b ≠ K.zero := fun h => hb0 (O.pos_mul_eq_zero _ _ ha ha0 h)

/-- **heat-lr upper, Q ≤ 0.7**: (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L) for 0 < Q, 10Q ≤ 7, L ≥ n + 2 -/
theorem upper7 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQn : Q ≠ K.zero)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (n L : Nat) (hL : n + 2 ≤ L) :
    O.le (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1)))
      (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) := by
  have qq0 : O.le K.zero (K.mul Q Q) := O.mul_nonneg _ _ hQ0 hQ0
  have qqn : K.mul Q Q ≠ K.zero := nz_mul K O Q Q hQ0 hQ0 hQn hQn
  have q2 : pwR K (K.mul Q Q) 2 = K.mul (K.mul K.one (K.mul Q Q)) (K.mul Q Q) := rfl
  have c4 := N0CellD.one_le_cN K O h1 4 (by decide)
  have c4n := N0CellD.ne_of_one_le K O h1 h10 _ c4
  have c0 : O.le K.zero (K.mul (cN K 4) (pwR K (K.mul Q Q) 2)) :=
    O.mul_nonneg _ _ (O.le_trans _ _ _ h1 c4) (ThetaDup5.pw_nn K O _ qq0 h1 2)
  have cn : K.mul (cN K 4) (pwR K (K.mul Q Q) 2) ≠ K.zero := by
    rw [q2, K.one_mul]
    exact nz_mul K O _ _ (O.le_trans _ _ _ h1 c4) (O.mul_nonneg _ _ qq0 qq0) c4n (nz_mul K O _ _ qq0 qq0 qqn qqn)
  obtain ⟨r, hr⟩ := LibNatSub.le_ex hL
  subst hr
  obtain ⟨p, hp | hp⟩ := parity n
  · subst hp
    have h := HeatLRPair.lr_even_small K O h1 h10 Q hQ0 h7 p r
    rw [show 2 * p + 1 + (r + 1) = 2 * p + 2 + r by lib_nat, c_eq K, c_eq K] at h
    rw [show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat]
    apply O.pos_cancel _ _ _ c0 cn
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h (N0Close.le_eq K O _ _ ?_))
    · generalize C K (hH K Q) (2 * p + 2 + r) (2 * p + 1) = a; generalize pwR K (K.mul Q Q) 2 = w
      generalize cN K 4 = d; generalize cN K (2 * p + 1) = b; lib_ring
    · generalize C K (hH K Q) (2 * p + 2 + r) (2 * p) = a; generalize pwR K Q (4 * p + 3) = u
      generalize pwR K (K.mul Q Q) 2 = w; generalize cN K 4 = d; generalize cN K (2 * p + 2) = b; lib_ring
  · subst hp
    have h := HeatLRPairO.lr_odd_small K O h1 h10 Q hQ0 h7 p r
    rw [show 2 * (p + 1) + (r + 1) = 2 * p + 1 + 2 + r by lib_nat, c_eq K, c_eq K] at h
    have h' : O.le (K.mul (cN K (2 * p + 1 + 1)) (K.mul (cN K 4)
        (K.mul (C K (hH K Q) (2 * p + 1 + 2 + r) (2 * p + 1 + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 1 + 2)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (C K (hH K Q) (2 * p + 1 + 2 + r) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) := h
    rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat]
    apply O.pos_cancel _ _ _ c0 cn
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h' (N0Close.le_eq K O _ _ ?_))
    · generalize C K (hH K Q) (2 * p + 1 + 2 + r) (2 * p + 1 + 1) = a; generalize pwR K (K.mul Q Q) 2 = w
      generalize cN K 4 = d; generalize cN K (2 * p + 1 + 1) = b; lib_ring
    · generalize C K (hH K Q) (2 * p + 1 + 2 + r) (2 * p + 1) = a; generalize pwR K Q (4 * p + 5) = u
      generalize pwR K (K.mul Q Q) 2 = w; generalize cN K 4 = d; generalize cN K (2 * p + 1 + 2) = b; lib_ring

/-- **G60 (b) at Q ≤ 0.7**: H·H ≼_LR K_Q at every n and every truncation L ≥ n + 2 -/
theorem lr_upper7 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQn : Q ≠ K.zero)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (n L : Nat) (hL : n + 2 ≤ L) :
    DecLR.LRat K O (C K (hH K Q) L) (HeatLRUpperK.kQ K Q) n := by
  unfold DecLR.LRat HeatLRUpperK.kQ
  have u := upper7 K O h1 h10 Q hQ0 hQn h7 n L hL
  have p0 := AreaLower.pw_nn K O Q hQ0 h1 (n * (n + 2))
  have v := O.mul_le_mul_right _ _ (pwR K Q (n * (n + 2))) u p0
  have eE : (n + 1) * (n + 1 + 2) = n * (n + 2) + (2 * n + 3) := by lib_nat
  rw [eE, GKS.pwR_add K Q (n * (n + 2)) (2 * n + 3), show n + 1 + 1 = n + 2 from rfl]
  rw [show K.mul (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1))) (pwR K Q (n * (n + 2)))
      = K.mul (C K (hH K Q) L (n + 1)) (K.mul (cN K (n + 1)) (pwR K Q (n * (n + 2)))) by lib_ring,
    show K.mul (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) (pwR K Q (n * (n + 2)))
      = K.mul (C K (hH K Q) L n) (K.mul (cN K (n + 2)) (K.mul (pwR K Q (n * (n + 2))) (pwR K Q (2 * n + 3)))) by lib_ring] at v
  exact v

end HeatLR7

#print axioms HeatLR7.pw_sq
#print axioms HeatLR7.c_eq
#print axioms HeatLR7.parity
#print axioms HeatLR7.nz_mul
#print axioms HeatLR7.upper7
#print axioms HeatLR7.lr_upper7
