/-
  ym/HeatLRHead — T45, G78m 6f-A′-2g: the heat-lr inequality for every n at 0 < Q, 20Q ≤ 19.
    cells_hyp       4 ≤ 5Q, 20Q ≤ 19 ⇒ 80000 ≤ 10^5·Q ≤ 95000 (the HeadCells range)
    upper_head      4 ≤ 5Q, 20Q ≤ 19, 1 ≤ n ≤ 18: (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L) at every L
                    (DiagBandE.lr_even_head / DiagBandO.lr_odd_head with the heads of HeadCells)
    lr_upper_head   the same as LRat (C(hH Q, L)) K_Q n
    lr_upper_all4   LRat at every n and every L for 0 < Q, 20Q ≤ 19
                    (5Q ≤ 4: HeatLRMidC / n = 0; 4 ≤ 5Q: heads for 1 ≤ n ≤ 18, HeatHalfC for n ≥ 19, n = 0 by HeatLRAll)
  Lean 4 core only, no axioms.
-/
import ym.HeadCells
import ym.HeatLRAll
import ym.DiagAsmO

namespace HeatLRHead

open YMChain LinkIntegral SU2Char HeatPair HeatR MigdalCone SecondRingC1 HeatLR7

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem scale_l (h1 : O.le K.zero K.one) (a b k : Nat) (x : R) (h : O.le (cN K a) (K.mul (cN K b) x)) :
    O.le (cN K (k * a)) (K.mul (cN K (k * b)) x) := by
  have m := O.mul_le_mul_right _ _ _ h (SU2CharExp.cN_nn K O h1 k)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
  · rw [SU2CharExp.cN_mul K k a]; generalize cN K k = u; generalize cN K a = v; lib_ring
  · rw [SU2CharExp.cN_mul K k b]; generalize cN K k = u; generalize cN K b = v; lib_ring

theorem scale_u (h1 : O.le K.zero K.one) (a b k : Nat) (x : R) (h : O.le (K.mul (cN K a) x) (cN K b)) :
    O.le (K.mul (cN K (k * a)) x) (cN K (k * b)) := by
  have m := O.mul_le_mul_right _ _ _ h (SU2CharExp.cN_nn K O h1 k)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
  · rw [SU2CharExp.cN_mul K k a]; generalize cN K k = u; generalize cN K a = v; lib_ring
  · rw [SU2CharExp.cN_mul K k b]; generalize cN K k = u; generalize cN K b = v; lib_ring

theorem cells_hyp (h1 : O.le K.zero K.one) (Q : R) (h45 : O.le (cN K 4) (K.mul (cN K 5) Q))
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) :
    O.le (cN K 80000) (K.mul (cN K 100000) Q) ∧ O.le (K.mul (cN K 100000) Q) (cN K 95000) :=
  ⟨scale_l K O h1 4 5 20000 Q h45, scale_u K O h1 20 19 5000 Q h19⟩

theorem le8E (q : Nat) (h : 2 * (q + 1) ≤ 18) : q ≤ 8 := by
  cases DiagAsmO.split2 7 q with
  | inl h8 => exact h8
  | inr hk =>
    obtain ⟨k, hk⟩ := hk
    subst hk
    exact absurd (Nat.le_trans (show 20 ≤ 2 * (7 + 2 + k + 1) by lib_nat_le) h) (by decide)

theorem le8O (p : Nat) (h : 2 * p + 1 ≤ 18) : p ≤ 8 := by
  cases DiagAsmO.split2 7 p with
  | inl h8 => exact h8
  | inr hk =>
    obtain ⟨k, hk⟩ := hk
    subst hk
    exact absurd (Nat.le_trans (show 19 ≤ 2 * (7 + 2 + k) + 1 by lib_nat_le) h) (by decide)

theorem upper_head (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hQn : Q ≠ K.zero) (n L : Nat) (h45 : O.le (cN K 4) (K.mul (cN K 5) Q))
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (hn : 1 ≤ n) (hn18 : n ≤ 18) :
    O.le (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1)))
      (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) := by
  obtain ⟨hl, hu⟩ := cells_hyp K O h1 Q h45 h19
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
    cases p with
    | zero => exact absurd hn (by decide)
    | succ q =>
      have h := DiagBandE.lr_even_head K O h1 h10 Q hQ0 hQn hQ1 h19 q
        (HeadCells.headE_all K O h1 h10 Q hQ0 hl hu q (le8E q hn18)) L
      rw [c_eq K, c_eq K] at h
      rw [show 2 * (2 * (q + 1)) + 3 = 4 * (q + 1) + 3 by lib_nat]
      apply O.pos_cancel _ _ _ c0 cn
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h (N0Close.le_eq K O _ _ ?_))
      · generalize C K (hH K Q) L (2 * (q + 1) + 1) = a; generalize pwR K (K.mul Q Q) 2 = w
        generalize cN K 4 = d; generalize cN K (2 * (q + 1) + 1) = b; lib_ring
      · generalize C K (hH K Q) L (2 * (q + 1)) = a; generalize pwR K Q (4 * (q + 1) + 3) = u
        generalize pwR K (K.mul Q Q) 2 = w; generalize cN K 4 = d; generalize cN K (2 * (q + 1) + 2) = b; lib_ring
  · subst hp
    have h := DiagBandO.lr_odd_head K O h1 h10 Q hQ0 hQn hQ1 h19 p
      (HeadCells.headO_all K O h1 h10 Q hQ0 hl hu p (le8O p hn18)) L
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

theorem lr_upper_head (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hQn : Q ≠ K.zero) (L n : Nat) (h45 : O.le (cN K 4) (K.mul (cN K 5) Q))
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (hn : 1 ≤ n) (hn18 : n ≤ 18) :
    DecLR.LRat K O (C K (hH K Q) L) (HeatLRUpperK.kQ K Q) n := by
  unfold DecLR.LRat HeatLRUpperK.kQ
  have u := upper_head K O h1 h10 Q hQ0 hQ1 hQn n L h45 h19 hn hn18
  have p0 := AreaLower.pw_nn K O Q hQ0 h1 (n * (n + 2))
  have v := O.mul_le_mul_right _ _ (pwR K Q (n * (n + 2))) u p0
  have eE : (n + 1) * (n + 1 + 2) = n * (n + 2) + (2 * n + 3) := by lib_nat
  rw [eE, GKS.pwR_add K Q (n * (n + 2)) (2 * n + 3), show n + 1 + 1 = n + 2 from rfl]
  rw [show K.mul (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1))) (pwR K Q (n * (n + 2)))
      = K.mul (C K (hH K Q) L (n + 1)) (K.mul (cN K (n + 1)) (pwR K Q (n * (n + 2)))) by lib_ring,
    show K.mul (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) (pwR K Q (n * (n + 2)))
      = K.mul (C K (hH K Q) L n) (K.mul (cN K (n + 2)) (K.mul (pwR K Q (n * (n + 2))) (pwR K Q (2 * n + 3)))) by lib_ring] at v
  exact v

theorem one_le_20 (Q : R) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) :
    O.le K.one (K.mul (cN K 20) (K.add K.one (K.neg Q))) := by
  have a := O.add_le_add _ _ _ _ h19 (O.le_refl (K.add K.one (K.neg (K.mul (cN K 20) Q))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))
  · generalize K.mul (cN K 20) Q = x; lib_ring
  · rw [show cN K 20 = K.add K.one (cN K 19) from rfl]
    generalize cN K 19 = c; lib_ring

/-- **heat-lr at every n**: 0 < Q, 20Q ≤ 19 -/
theorem lr_upper_all4 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hQn : Q ≠ K.zero) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (n L : Nat) :
    DecLR.LRat K O (C K (hH K Q) L) (HeatLRUpperK.kQ K Q) n := by
  have n20 := one_le_20 K O Q h19
  cases n with
  | zero => exact HeatLRAll.lr_upper_all3 K O h1 h10 Q hQ0 hQ1 hQn 0 L (Or.inr (Or.inr (Or.inr ⟨rfl, 20, n20⟩)))
  | succ m =>
    cases O.le_total (K.mul (cN K 5) Q) (cN K 4) with
    | inl h4 => exact HeatLRMidC.lr_upper_mid K O h1 h10 Q hQ0 hQ1 hQn L (m + 1) h4 (by lib_nat_le)
    | inr h45 =>
      cases DiagAsmO.split2 16 m with
      | inl hm => exact lr_upper_head K O h1 h10 Q hQ0 hQ1 hQn L (m + 1) h45 h19 (by lib_nat_le) (Nat.succ_le_succ hm)
      | inr hk =>
        obtain ⟨k, hk⟩ := hk
        subst hk
        have q1 : O.le K.zero (K.add K.one (K.neg Q)) := AltSum.le_sub K O _ _ hQ1
        have c20 := SU2CharExp.cN_mono K O h1 20 (16 + 2 + k + 1 + 1) (by lib_nat_le)
        exact HeatHalfC.lr_upper_half K O h1 h10 Q hQ0 hQ1 hQn L (16 + 2 + k + 1)
          (O.le_trans _ _ _ n20 (O.mul_le_mul_right _ _ _ c20 q1))

end HeatLRHead

#print axioms HeatLRHead.scale_l
#print axioms HeatLRHead.scale_u
#print axioms HeatLRHead.cells_hyp
#print axioms HeatLRHead.le8E
#print axioms HeatLRHead.le8O
#print axioms HeatLRHead.upper_head
#print axioms HeatLRHead.lr_upper_head
#print axioms HeatLRHead.one_le_20
#print axioms HeatLRHead.lr_upper_all4
