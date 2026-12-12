/-
  ym/HeatLRAll — T45, G78m: the heat-product LR inequality in the ladder's form, all proved regimes together:
    upper_n0, lr_upper_n0   n = 0 at every L when N(1 − Q) ≥ 1 for some N (HeatN0Box)
    lr_upper_all3           LRat (C(hH Q, L)) K_Q n whenever 10Q ≤ 7, or 5Q ≤ 4 and n ≥ 1, or (n+1)(1 − Q) ≥ 1,
                            or n = 0 (and Q < 1 in the Archimedean sense above)
  Open: 4/5 < Q < 1 with 1 ≤ n and (n+1)(1 − Q) < 1.
  Lean 4 core only, no axioms.
-/
import ym.HeatLRMidC
import ym.HeatN0Box

namespace HeatLRAll

open YMChain LinkIntegral SU2Char HeatPair HeatR MigdalCone SecondRingC1 HeatLR7

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem upper_n0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (hQn : Q ≠ K.zero)
    (L N : Nat) (hN : O.le K.one (K.mul (cN K N) (K.add K.one (K.neg Q)))) :
    O.le (K.mul (cN K (0 + 1)) (C K (hH K Q) L (0 + 1)))
      (K.mul (cN K (0 + 2)) (K.mul (pwR K Q (2 * 0 + 3)) (C K (hH K Q) L 0))) := by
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
  have h := HeatN0Box.lr_n0 K O h1 h10 Q hQ0 hQ1 N hN L
  rw [c_eq K, c_eq K] at h
  apply O.pos_cancel _ _ _ c0 cn
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h (N0Close.le_eq K O _ _ ?_))
  · show K.mul (K.mul (cN K 1) (C K (hH K Q) L 1)) (K.mul (cN K 4) (pwR K (K.mul Q Q) 2))
      = K.mul (cN K 1) (K.mul (cN K 4) (K.mul (C K (hH K Q) L 1) (pwR K (K.mul Q Q) 2)))
    generalize C K (hH K Q) L 1 = a; generalize pwR K (K.mul Q Q) 2 = w
    generalize cN K 4 = d; generalize cN K 1 = b; lib_ring
  · show K.mul (cN K 2) (K.mul (pwR K Q 3) (K.mul (cN K 4) (K.mul (C K (hH K Q) L 0) (pwR K (K.mul Q Q) 2))))
      = K.mul (K.mul (cN K 2) (K.mul (pwR K Q 3) (C K (hH K Q) L 0))) (K.mul (cN K 4) (pwR K (K.mul Q Q) 2))
    generalize C K (hH K Q) L 0 = a; generalize pwR K Q 3 = u
    generalize pwR K (K.mul Q Q) 2 = w; generalize cN K 4 = d; generalize cN K 2 = b; lib_ring

theorem lr_upper_n0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hQn : Q ≠ K.zero) (L N : Nat) (hN : O.le K.one (K.mul (cN K N) (K.add K.one (K.neg Q)))) :
    DecLR.LRat K O (C K (hH K Q) L) (HeatLRUpperK.kQ K Q) 0 := by
  unfold DecLR.LRat HeatLRUpperK.kQ
  have u := upper_n0 K O h1 h10 Q hQ0 hQ1 hQn L N hN
  have p0 := AreaLower.pw_nn K O Q hQ0 h1 (0 * (0 + 2))
  have v := O.mul_le_mul_right _ _ (pwR K Q (0 * (0 + 2))) u p0
  have eE : (0 + 1) * (0 + 1 + 2) = 0 * (0 + 2) + (2 * 0 + 3) := by lib_nat
  rw [eE, GKS.pwR_add K Q (0 * (0 + 2)) (2 * 0 + 3), show 0 + 1 + 1 = 0 + 2 from rfl]
  rw [show K.mul (K.mul (cN K (0 + 1)) (C K (hH K Q) L (0 + 1))) (pwR K Q (0 * (0 + 2)))
      = K.mul (C K (hH K Q) L (0 + 1)) (K.mul (cN K (0 + 1)) (pwR K Q (0 * (0 + 2)))) by lib_ring,
    show K.mul (K.mul (cN K (0 + 2)) (K.mul (pwR K Q (2 * 0 + 3)) (C K (hH K Q) L 0))) (pwR K Q (0 * (0 + 2)))
      = K.mul (C K (hH K Q) L 0) (K.mul (cN K (0 + 2)) (K.mul (pwR K Q (0 * (0 + 2))) (pwR K Q (2 * 0 + 3)))) by lib_ring] at v
  exact v

/-- **heat-lr at n**: 10Q ≤ 7; or 5Q ≤ 4 and n ≥ 1; or (n+1)(1 − Q) ≥ 1; or n = 0 and N(1 − Q) ≥ 1 for some N -/
theorem lr_upper_all3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hQn : Q ≠ K.zero) (n L : Nat)
    (h : O.le (K.mul (cN K 10) Q) (cN K 7) ∨ (O.le (K.mul (cN K 5) Q) (cN K 4) ∧ 1 ≤ n)
      ∨ O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg Q)))
      ∨ (n = 0 ∧ ∃ N, O.le K.one (K.mul (cN K N) (K.add K.one (K.neg Q))))) :
    DecLR.LRat K O (C K (hH K Q) L) (HeatLRUpperK.kQ K Q) n := by
  cases h with
  | inl h7 => exact HeatLRMidC.lr_upper_all2 K O h1 h10 Q hQ0 hQ1 hQn n L (Or.inl h7)
  | inr h =>
    cases h with
    | inl hm => exact HeatLRMidC.lr_upper_all2 K O h1 h10 Q hQ0 hQ1 hQn n L (Or.inr (Or.inl hm))
    | inr h =>
      cases h with
      | inl hk => exact HeatLRMidC.lr_upper_all2 K O h1 h10 Q hQ0 hQ1 hQn n L (Or.inr (Or.inr hk))
      | inr h0 =>
        obtain ⟨hn, N, hN⟩ := h0
        subst hn
        exact lr_upper_n0 K O h1 h10 Q hQ0 hQ1 hQn L N hN

end HeatLRAll

#print axioms HeatLRAll.upper_n0
#print axioms HeatLRAll.lr_upper_n0
#print axioms HeatLRAll.lr_upper_all3
