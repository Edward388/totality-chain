/-
  ym/HeatLR7G — T45, G60 raised to Q ≤ 0.7 at every truncation: with HeatLRPairG,
    upper7G        (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L)      (0 < Q, 10Q ≤ 7, every n, L)
    lr_upper7G     LRat (C(hH Q, L)) K_Q n
    first_step7    HeatFirstStep.first_step for 0 < Q, 10Q ≤ 7 (was 2Q ≤ 1): a v-good X = K_{Q²}·g of length M+2
                   (g nonincreasing) has X·X ≼_LR K_Q at every level
  Lean 4 core only, no axioms.
-/
import ym.HeatLRPairG
import ym.HeatLR7
import ym.HeatFirstStep

namespace HeatLR7G

open YMChain LinkIntegral SU2Char HeatPair HeatR MigdalCone SecondRingC1 HeatLR7

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem upper7G (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQn : Q ≠ K.zero)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (n L : Nat) :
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
    have h := HeatLRPairG.lr_even_G K O h1 h10 Q hQ0 h7 p L
    rw [c_eq K, c_eq K] at h
    rw [show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat]
    apply O.pos_cancel _ _ _ c0 cn
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h (N0Close.le_eq K O _ _ ?_))
    · generalize C K (hH K Q) L (2 * p + 1) = a; generalize pwR K (K.mul Q Q) 2 = w
      generalize cN K 4 = d; generalize cN K (2 * p + 1) = b; lib_ring
    · generalize C K (hH K Q) L (2 * p) = a; generalize pwR K Q (4 * p + 3) = u
      generalize pwR K (K.mul Q Q) 2 = w; generalize cN K 4 = d; generalize cN K (2 * p + 2) = b; lib_ring
  · subst hp
    have h := HeatLRPairG.lr_odd_G K O h1 h10 Q hQ0 h7 p L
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

theorem lr_upper7G (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQn : Q ≠ K.zero)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (L n : Nat) :
    DecLR.LRat K O (C K (hH K Q) L) (HeatLRUpperK.kQ K Q) n := by
  unfold DecLR.LRat HeatLRUpperK.kQ
  have u := upper7G K O h1 h10 Q hQ0 hQn h7 n L
  have p0 := AreaLower.pw_nn K O Q hQ0 h1 (n * (n + 2))
  have v := O.mul_le_mul_right _ _ (pwR K Q (n * (n + 2))) u p0
  have eE : (n + 1) * (n + 1 + 2) = n * (n + 2) + (2 * n + 3) := by lib_nat
  rw [eE, GKS.pwR_add K Q (n * (n + 2)) (2 * n + 3), show n + 1 + 1 = n + 2 from rfl]
  rw [show K.mul (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1))) (pwR K Q (n * (n + 2)))
      = K.mul (C K (hH K Q) L (n + 1)) (K.mul (cN K (n + 1)) (pwR K Q (n * (n + 2)))) by lib_ring,
    show K.mul (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) (pwR K Q (n * (n + 2)))
      = K.mul (C K (hH K Q) L n) (K.mul (cN K (n + 2)) (K.mul (pwR K Q (n * (n + 2))) (pwR K Q (2 * n + 3)))) by lib_ring] at v
  exact v

/-- 10Q ≤ 7 ⇒ 2 (Q²)² ≤ 1 -/
theorem q4 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) : O.le (K.mul (cN K 2) (pwR K (pwR K Q 2) 2)) K.one := by
  have f := PairN.small_facts K O h1 h10 Q hQ0 h7
  have e : pwR K (pwR K Q 2) 2 = K.mul (pwR K Q 3) Q := by
    show K.mul (K.mul K.one (K.mul (K.mul K.one Q) Q)) (K.mul (K.mul K.one Q) Q)
      = K.mul (K.mul (K.mul (K.mul K.one Q) Q) Q) Q
    lib_ring
  rw [e]
  have p3 := ThetaDup5.pw_nn K O Q hQ0 h1 3
  have a := N0CellC.mul_le_l K O _ _ _ p3 f.1
  rw [show K.mul (pwR K Q 3) K.one = pwR K Q 3 by lib_ring] at a
  have c5 := N0CellD.one_le_cN K O h1 5 (by decide)
  apply O.pos_cancel _ _ (cN K 5) (O.le_trans _ _ _ h1 c5) (N0CellD.ne_of_one_le K O h1 h10 _ c5)
  have b := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 2) (O.le_trans _ _ _
    (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 5) a) f.2.1)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 4 5 (by decide))
      (N0Close.le_eq K O _ _ (K.one_mul _).symm))))
  · generalize cN K 2 = a2; generalize cN K 5 = a5; generalize pwR K Q 3 = u; lib_ring
  · exact (SU2CharExp.cN_mul K 2 2).symm

/-- **G60 (a) at Q ≤ 0.7**: one product of a weight below K_{Q²} lies below K_Q, at every level -/
theorem first_step7 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQne : Q ≠ K.zero) (h7 : O.le (K.mul (cN K 10) Q) (cN K 7))
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K Q 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    DecLR.LRat K O (cgc K Xl Xl) (HeatLRUpperK.kQ K Q) n := by
  have ⟨xb, _, _, _⟩ := hXg
  have hQ1 : O.le Q K.one := (PairN.small_facts K O h1 h10 Q hQ0 h7).1
  have q0 := AreaLower.pw_nn K O Q hQ0 h1 2
  have q1 : O.le (pwR K Q 2) K.one := Tail.pw_le_one K O h1 Q hQ0 hQ1 2
  have qne := HeatGood.pw_ne K O h1 Q hQ0 hQne h10 2
  have hq2 := q4 K O h1 h10 Q hQ0 h7
  have Cnn := fun t => SecondRingA1.C_nn K O h1 (SecondRingC1.hH K Q) (SecondRingC1.hH_nn K O h1 Q hQ0) (M + 2) t
  have xxn := fun t => HeatL1All.cgc_nn K O Xl Xl (M + 1) hX xb xb t
  cases Nat.lt_or_ge (n + 1) (2 * M + 3) with
  | inl h =>
    have h1' := HeatL1All.heat_first K O F h1 h10 (pwR K Q 2) q0 q1 qne hq2 Xl hXg M hX g hg hg0 hxy n
    rw [HeatFirstStep.heat_C, HeatFirstStep.heat_C] at h1'
    exact HeatFirstStep.lr_at K O (cgc K Xl Xl) (SecondRingC1.C K (SecondRingC1.hH K Q) (M + 2)) (HeatLRUpperK.kQ K Q) n
      (Cnn n) (Cnn (n + 1))
      (HeatFirstStep.C_ne K O h1 h10 Q hQ0 hQne M n (Nat.le_of_succ_le (Nat.le_of_lt_succ h)))
      (HeatFirstStep.C_ne K O h1 h10 Q hQ0 hQne M (n + 1) (Nat.le_of_lt_succ h))
      (xxn n) (HeatLRUpperK.kQ_nn K O Q h1 hQ0 n) h1'
      (lr_upper7G K O h1 h10 Q hQ0 hQne h7 (M + 2) n)
  | inr h =>
    unfold DecLR.LRat
    rw [L1Full.cgc_far K Xl M hX (n + 1) h, show K.mul K.zero (HeatLRUpperK.kQ K Q n) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (xxn n) (HeatLRUpperK.kQ_nn K O Q h1 hQ0 (n + 1))

end HeatLR7G

#print axioms HeatLR7G.upper7G
#print axioms HeatLR7G.lr_upper7G
#print axioms HeatLR7G.q4
#print axioms HeatLR7G.first_step7
