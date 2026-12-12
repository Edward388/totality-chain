/-
  ym/HeatHalfC — T45, G78m 6f-A′-2e in the ladder's forms: for 0 < Q ≤ 1 and (n+1)(1 − Q) ≥ 1,
    upper_half      (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L)   at every L
    lr_upper_half   LRat (C(hH Q, L)) K_Q n
    lr_upper_all    LRat at n for every L whenever 10Q ≤ 7 or (n+1)(1 − Q) ≥ 1
  Lean 4 core only, no axioms.
-/
import ym.HeatHalfBox
import ym.HeatLR7G

namespace HeatHalfC

open YMChain LinkIntegral SU2Char HeatPair HeatR MigdalCone SecondRingC1 HeatLR7

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem upper_half (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (hQn : Q ≠ K.zero)
    (n L : Nat) (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg Q)))) :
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
  obtain ⟨p, hp | hp⟩ := parity n
  · subst hp
    have h := HeatHalfBox.lr_halfE K O h1 h10 Q hQ0 hQ1 p L hk
    rw [c_eq K, c_eq K] at h
    rw [show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat]
    apply O.pos_cancel _ _ _ c0 cn
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h (N0Close.le_eq K O _ _ ?_))
    · generalize C K (hH K Q) L (2 * p + 1) = a; generalize pwR K (K.mul Q Q) 2 = w
      generalize cN K 4 = d; generalize cN K (2 * p + 1) = b; lib_ring
    · generalize C K (hH K Q) L (2 * p) = a; generalize pwR K Q (4 * p + 3) = u
      generalize pwR K (K.mul Q Q) 2 = w; generalize cN K 4 = d; generalize cN K (2 * p + 2) = b; lib_ring
  · subst hp
    have h := HeatHalfBox.lr_halfO K O h1 h10 Q hQ0 hQ1 p L hk
    rw [c_eq K, c_eq K] at h
    have h' : O.le (K.mul (cN K (2 * p + 1 + 1)) (K.mul (cN K 4)
        (K.mul (C K (hH K Q) L (2 * p + 1 + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 1 + 2)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (C K (hH K Q) L (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) := h
    rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat]
    apply O.pos_cancel _ _ _ c0 cn
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h' (N0Close.le_eq K O _ _ ?_))
    · generalize C K (hH K Q) L (2 * p + 1 + 1) = a; generalize pwR K (K.mul Q Q) 2 = w
      generalize cN K 4 = d; generalize cN K (2 * p + 1 + 1) = b; lib_ring
    · generalize C K (hH K Q) L (2 * p + 1) = a; generalize pwR K Q (4 * p + 5) = u
      generalize pwR K (K.mul Q Q) 2 = w; generalize cN K 4 = d; generalize cN K (2 * p + 1 + 2) = b; lib_ring

theorem lr_upper_half (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (hQn : Q ≠ K.zero)
    (L n : Nat) (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg Q)))) :
    DecLR.LRat K O (C K (hH K Q) L) (HeatLRUpperK.kQ K Q) n := by
  unfold DecLR.LRat HeatLRUpperK.kQ
  have u := upper_half K O h1 h10 Q hQ0 hQ1 hQn n L hk
  have p0 := AreaLower.pw_nn K O Q hQ0 h1 (n * (n + 2))
  have v := O.mul_le_mul_right _ _ (pwR K Q (n * (n + 2))) u p0
  have eE : (n + 1) * (n + 1 + 2) = n * (n + 2) + (2 * n + 3) := by lib_nat
  rw [eE, GKS.pwR_add K Q (n * (n + 2)) (2 * n + 3), show n + 1 + 1 = n + 2 from rfl]
  rw [show K.mul (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1))) (pwR K Q (n * (n + 2)))
      = K.mul (C K (hH K Q) L (n + 1)) (K.mul (cN K (n + 1)) (pwR K Q (n * (n + 2)))) by lib_ring,
    show K.mul (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) (pwR K Q (n * (n + 2)))
      = K.mul (C K (hH K Q) L n) (K.mul (cN K (n + 2)) (K.mul (pwR K Q (n * (n + 2))) (pwR K Q (2 * n + 3)))) by lib_ring] at v
  exact v

/-- **heat-lr at n**: either 10Q ≤ 7 or (n+1)(1 − Q) ≥ 1 -/
theorem lr_upper_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hQn : Q ≠ K.zero) (n L : Nat)
    (h : O.le (K.mul (cN K 10) Q) (cN K 7) ∨ O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg Q)))) :
    DecLR.LRat K O (C K (hH K Q) L) (HeatLRUpperK.kQ K Q) n := by
  cases h with
  | inl h7 => exact HeatLR7G.lr_upper7G K O h1 h10 Q hQ0 hQn h7 L n
  | inr hk => exact lr_upper_half K O h1 h10 Q hQ0 hQ1 hQn L n hk

end HeatHalfC

#print axioms HeatHalfC.upper_half
#print axioms HeatHalfC.lr_upper_half
#print axioms HeatHalfC.lr_upper_all
