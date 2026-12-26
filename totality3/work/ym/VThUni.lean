/-
  ym/VThUni — T45, MK-dec step M8 (b): the window facts of the heat recursion hold from one box on, for every Q ≤ P0.
  ym/VLrClose.wd_ev gives a box R0(Q) for each Q; its constants come from the Archimedean property applied to powers of 1 − Q, and
  1 − Q ≥ 1 − P0, so the box chosen for P0 serves all Q ≤ P0:
    tail_uni   256 (L+1)⁴ Q^{L²} ≤ δ for L ≥ M, uniformly in Q ≤ P0
    th3_uni    3 ≤ ϑ₃(y)² (1 − y²) for N ≥ M, uniformly in 0.656 ≤ y ≤ y0 < 1
    th_uni     the three theta bounds of ym/VThEv.th_ev, uniformly in Q ≤ P0
    wd_uni     **∃ R0, ∀ Q ≤ P0 (with the parameters Cx), ∀ r' ≥ R0, Wd**
  Hypothesis on the ordered field: Archimedean.  Lean 4 core only, no axioms.
-/
import ym.VLrClose
import ym.MKDecFlow

namespace VThUni

open YMChain LinkIntegral SU2Char VTh4x ThetaBound3 VTh3Lo VThEv

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sub_pos (Q P0 : R) (h : O.le Q P0) (hd : YMChain.Pos K O (K.add K.one (K.neg P0))) : YMChain.Pos K O (K.add K.one (K.neg Q)) := by
  have p := UVRec.to_sub K O _ _ h
  have e : K.add K.one (K.neg Q) = K.add (K.add P0 (K.neg Q)) (K.add K.one (K.neg P0)) := by lib_ring
  rw [e]
  exact ⟨UVRec.nn_add K O _ _ p hd.1, DiagRho.add_ne K O _ _ p hd.1 hd.2⟩

theorem x_pos (P0 : R) (hP : O.le K.zero P0) (hd : YMChain.Pos K O (K.add K.one (K.neg P0))) :
    YMChain.Pos K O (K.add K.one (K.neg (K.mul P0 P0))) := by
  have e : K.add K.one (K.neg (K.mul P0 P0)) = K.add (K.mul P0 (K.add K.one (K.neg P0))) (K.add K.one (K.neg P0)) := by lib_ring
  have p := O.mul_nonneg _ _ hP hd.1
  rw [e]
  exact ⟨UVRec.nn_add K O _ _ p hd.1, DiagRho.add_ne K O _ _ p hd.1 hd.2⟩

theorem x_mono (Q P0 : R) (hQ : O.le K.zero Q) (h : O.le Q P0) :
    O.le (K.add K.one (K.neg (K.mul P0 P0))) (K.add K.one (K.neg (K.mul Q Q))) :=
  UVRec.of_cert K O _ _ _ (UVRec.to_sub K O _ _ (VTh3Lo.sq_mono K O _ _ hQ h)) (by lib_ring)

theorem four_mono (a b : R) (ha : O.le K.zero a) (h : O.le a b) :
    O.le (K.mul (K.mul a a) (K.mul a a)) (K.mul (K.mul b b) (K.mul b b)) :=
  VTh3Lo.sq_mono K O _ _ (O.mul_nonneg _ _ ha ha) (VTh3Lo.sq_mono K O _ _ ha h)

theorem ys_mono (Q P0 : R) (hQ : O.le K.zero Q) (h : O.le Q P0) : ∀ i, O.le (ys K Q i) (ys K P0 i)
  | 0 => h
  | i + 1 => VTh3Lo.sq_mono K O _ _ (ys_nn i) (ys_mono Q P0 hQ h i)
where
  ys_nn : ∀ i, O.le K.zero (ys K Q i)
    | 0 => hQ
    | i + 1 => O.mul_nonneg _ _ (ys_nn i) (ys_nn i)

/-- the tail bound for every Q ≤ P0 -/
theorem tail_uni (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (P0 : R) (hP0 : O.le K.zero P0) (hdP : YMChain.Pos K O (K.add K.one (K.neg P0))) (δ : R) (hδ : YMChain.Pos K O δ) :
    ∃ M, 5 ≤ M ∧ ∀ Q, O.le K.zero Q → O.le Q P0 → ∀ L, M ≤ L →
      O.le (K.mul (cN K (256 * ((L + 1) * (L + 1) * ((L + 1) * (L + 1))))) (pwR K Q (L * L))) δ := by
  obtain ⟨M, h5, H⟩ := VTailEv.tail_ev K O h1 h10 harch P0 hP0 hdP δ hδ
  exact ⟨M, h5, fun Q hQ hQP L hL => O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 _)
    (VTh3Lo.mono K O h1 Q P0 hQ hQP (L * L))) (H L hL)⟩

/-- the crossover search of ym/VTh3Lo.scale with the bound on its result -/
theorem scale2 (h1 : O.le K.zero K.one) (D : R) (hD0 : O.le K.zero D) : ∀ n k, 2 ≤ k → O.le (K.mul (cN K (k * k)) (K.mul (cN K 25) D)) (cN K 4) →
    O.le (cN K 4) (K.mul (cN K ((k + n + 1) * (k + n + 1))) (K.mul (cN K 25) D)) →
    ∃ m, 2 ≤ m ∧ m ≤ k + n ∧ O.le (K.mul (cN K (m * m)) (K.mul (cN K 25) D)) (cN K 4) ∧ O.le (cN K 4) (K.mul (cN K ((m + 1) * (m + 1))) (K.mul (cN K 25) D))
  | 0, k, h2, a, b => ⟨k, h2, Nat.le_refl _, a, b⟩
  | n + 1, k, h2, a, b => by
    cases O.le_total (cN K 4) (K.mul (cN K ((k + 1) * (k + 1))) (K.mul (cN K 25) D)) with
    | inl c => exact ⟨k, h2, Nat.le_add_right _ _, a, c⟩
    | inr c => 
      obtain ⟨m, m2, mk, ma, mb⟩ := scale2 h1 D hD0 n (k + 1) (Nat.le_trans h2 (Nat.le_succ k)) c (by rw [show k + 1 + n + 1 = k + (n + 1) + 1 by lib_nat]; exact b)
      exact ⟨m, m2, by rw [show k + (n + 1) = k + 1 + n by lib_nat]; exact mk, ma, mb⟩

/-- **3 ≤ ϑ₃(y)²(1 − y²)** for 0.656 ≤ y ≤ y0, on all boxes from one on -/
theorem th3_uni (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (y0 : R) (hd0 : YMChain.Pos K O (K.add K.one (K.neg y0))) :
    ∃ M, ∀ y, O.le (cN K 656) (K.mul (cN K 1000) y) → O.le y y0 → ∀ N, M ≤ N →
      O.le (cN K 3) (K.mul (K.mul (ThetaBound3.th3 K y N) (ThetaBound3.th3 K y N)) (K.add K.one (K.neg (K.mul y y)))) := by
  have p250 := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 24) hd0
  have ⟨n, hn⟩ := harch _ (cN K 4) p250.1 p250.2
  have hn0 : O.le (cN K 4) (K.mul (cN K n) (K.mul (cN K 25) (K.add K.one (K.neg y0)))) := by
    cases O.le_total (cN K 4) (K.mul (cN K n) (K.mul (cN K 25) (K.add K.one (K.neg y0)))) with
    | inl h => exact h
    | inr h => exact absurd h hn
  refine ⟨4 * (2 + n), fun y hy hyy N hN => ?_⟩
  have hd := sub_pos K O y y0 hyy hd0
  have g0 := B2Box.pos_succ K O h1 h10 999
  have hy0 : O.le K.zero y := B2Box.nn_cancel K O _ _ g0 (O.le_trans _ _ _ (B2Box.cN_nn K O h1 656) hy)
  have hy1 : O.le y K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have e1000 : cN K 1000 = K.mul (cN K 40) (cN K 25) := SU2CharExp.cN_mul K 40 25
  cases O.le_total (K.mul (cN K 1000) y) (cN K 960) with
  | inl hu =>
    refine small K O h1 h10 y hy1 _ ?_ hy hu
    have b := blocks K O h1 y hy0 hy1 1 N (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_trans (by decide) (Nat.le_add_right 2 n))) hN)
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) b
    have e : pwR K y (1 * 1) = y := K.one_mul y
    rw [e]
    show _ = K.add K.one (K.mul (K.mul (cN K 2) (K.add K.one K.zero)) (S4 K y))
    generalize cN K 2 = c
    generalize S4 K y = s
    lib_ring
  | inr hu =>
    -- 25 (1 − y) ≤ 1
    have hD : O.le (K.mul (cN K 25) (K.add K.one (K.neg y))) K.one := by
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 39)
      refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ hu) (R2aAbs.leq K O _ _ ?_)
      have e960 : cN K 960 = K.mul (cN K 40) (cN K 24) := SU2CharExp.cN_mul K 40 24
      have b : cN K 25 = K.add K.one (cN K 24) := rfl
      rw [e1000, e960, b]
      generalize cN K 24 = x
      generalize cN K 40 = z
      lib_ring
    have p25 := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 24) hd
    have hn' : O.le (cN K 4) (K.mul (cN K n) (K.mul (cN K 25) (K.add K.one (K.neg y)))) := by
      refine O.le_trans _ _ _ hn0 (N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 n) (N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 25) ?_))
      exact UVRec.of_cert K O _ _ _ (UVRec.to_sub K O _ _ hyy) (by lib_ring)
    have top : O.le (cN K 4) (K.mul (cN K ((2 + n + 1) * (2 + n + 1))) (K.mul (cN K 25) (K.add K.one (K.neg y)))) := by
      refine O.le_trans _ _ _ hn' (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ ?_) p25.1)
      rw [show (2 + n + 1) * (2 + n + 1) = n + (n * n + 5 * n + 9) by lib_nat]
      exact Nat.le_add_right _ _
    have st : O.le (K.mul (cN K (2 * 2)) (K.mul (cN K 25) (K.add K.one (K.neg y)))) (cN K 4) := by
      have t := O.mul_le_mul_right _ _ _ hD (B2Box.cN_nn K O h1 4)
      rw [K.one_mul] at t
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) t
      exact K.mul_comm _ _
    have ⟨k, hk2, hkn, ka, kb⟩ := scale2 K O h1 _ hd.1 n 2 (Nat.le_refl 2) st top
    have hNk : 4 * k ≤ N := Nat.le_trans (Nat.mul_le_mul_left 4 hkn) hN
    refine large K O h1 h10 y (cN K k) _ hy1 (B2Box.cN_nn K O h1 k) hD ?_ ?_ ?_
    · have b := blocks K O h1 y hy0 hy1 k N hNk
      have be := ThetaLow.bern K O h1 y hy0 hy1 (k * k)
      rw [SU2CharExp.cN_mul K k k] at be
      refine O.le_trans _ _ _ ?_ b
      have u0 : O.le K.zero (K.add K.one (K.neg (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) := by
        apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 24)
        rw [SU2CharExp.cN_mul] at ka
        refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ka) (B2Box.cN_nn K O h1 21)) (R2aAbs.leq K O _ _ ?_)
        have b : cN K 25 = K.add (cN K 4) (cN K 21) := SU2Char.cN_add K 4 21
        rw [b]
        generalize cN K 4 = c4
        generalize cN K 21 = c21
        generalize cN K k = m
        lib_ring
      have sm := s4_mono K O h1 _ _ u0 be
      have t := O.mul_le_mul_right _ _ _ sm (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (B2Box.cN_nn K O h1 k))
      apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ t) h1) (R2aAbs.leq K O _ _ ?_)
      generalize S4 K (pwR K y (k * k)) = a
      generalize S4 K (K.add K.one (K.neg (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) = b
      generalize K.mul (cN K 2) (cN K k) = c
      lib_ring
    · rw [SU2CharExp.cN_mul] at ka
      have t := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 40) (VHPart.le_sub K O _ _ ka)
      apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
      have e : cN K 1000 = K.add (cN K 840) (K.mul (cN K 40) (cN K 4)) := by
        rw [← SU2CharExp.cN_mul K 40 4]; exact SU2Char.cN_add K 840 160
      have e' : K.mul (cN K 1000) (K.add K.one (K.neg (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y)))))
          = K.add (cN K 1000) (K.neg (K.mul (cN K 1000) (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) := by
        generalize cN K 1000 = a
        generalize cN K k = b
        lib_ring
      rw [e']
      rw [show K.add (cN K 1000) (K.neg (K.mul (cN K 1000) (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y)))))
        = K.add (K.add (cN K 840) (K.mul (cN K 40) (cN K 4))) (K.neg (K.mul (K.mul (cN K 40) (cN K 25)) (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) by rw [← e, ← e1000]]
      generalize cN K 840 = a
      generalize cN K 40 = b
      generalize cN K 4 = c
      generalize cN K 25 = d
      generalize cN K k = m
      lib_ring
    · -- 9 k² ≥ 4 (k+1)²
      have ⟨r, hr⟩ := VQChunk.le_ex hk2
      have nk : 4 * ((k + 1) * (k + 1)) ≤ 9 * (k * k) := by
        rw [hr, show 9 * ((2 + r) * (2 + r)) = 4 * ((2 + r + 1) * (2 + r + 1)) + (12 * r + 5 * (r * r)) by lib_nat]
        exact Nat.le_add_right _ _
      have c := GaussMom.cN_mono K O h1 _ _ nk
      rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul K 9, SU2CharExp.cN_mul K k k] at c
      have c' := O.mul_nonneg _ _ p25.1 (VHPart.le_sub K O _ _ c)
      have kb' := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (VHPart.le_sub K O _ _ kb)
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 8)
      have t := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 40) (HeatGoodL.add_nn K O _ _ c' kb')
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ t h1) (R2aAbs.leq K O _ _ ?_)
      have e : K.add (K.mul (cN K 9) (cN K 929)) (K.mul (cN K 40) (K.mul (cN K 4) (cN K 4))) = K.add (K.mul (cN K 9) (cN K 1000)) K.one := by
        rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2Char.cN_add]
        show cN K (9000 + 1) = _
        rw [SU2Char.cN_add]
        show K.add _ (K.add K.one K.zero) = K.add (cN K (9 * 1000)) K.one
        rw [show 9 * 1000 = 9000 by rfl]
        generalize cN K 9000 = x
        lib_ring
      have e2 : K.mul (cN K 9) (cN K 929) = K.add (K.add (K.mul (cN K 9) (K.mul (cN K 40) (cN K 25))) K.one) (K.neg (K.mul (cN K 40) (K.mul (cN K 4) (cN K 4)))) := by
        rw [← e1000, ← e]
        generalize K.mul (cN K 9) (cN K 929) = x
        generalize K.mul (cN K 40) (K.mul (cN K 4) (cN K 4)) = y
        lib_ring
      have e3 : ∀ X, K.mul (cN K 9) (K.add (cN K 929) (K.neg (K.mul (cN K 1000) X)))
          = K.add (K.mul (cN K 9) (cN K 929)) (K.neg (K.mul (cN K 9) (K.mul (cN K 1000) X))) := fun X => by
        generalize cN K 9 = a
        generalize cN K 929 = b
        generalize cN K 1000 = c
        lib_ring
      rw [e3, e2, e1000]
      generalize cN K ((k + 1) * (k + 1)) = v
      generalize cN K 40 = b
      generalize cN K 4 = c
      generalize cN K 25 = d
      generalize cN K 9 = f
      generalize cN K k = m
      ring_z

section uni
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
  (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (F : OField.OF K O)
  (P0 : R) (hP0 : O.le K.zero P0) (hdP : YMChain.Pos K O (K.add K.one (K.neg P0)))

include h1 h10 harch F hP0 hdP in
/-- **the theta bounds for every Q ≤ P0 from one box on** -/
theorem th_uni : ∃ M, 5 ≤ M ∧ ∀ Q, O.le K.zero Q → O.le Q P0 → O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one → ∀ N, M ≤ N →
      O.le (cN K 3) (K.mul (K.mul (th3 K Q N) (th3 K Q N)) (K.add K.one (K.neg (K.mul Q Q))))
      ∧ B K O (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 729) (K.mul (th3 K Q N) (th4 K Q N)))
      ∧ B K O (K.mul (cN K 3) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 4) (K.mul (th3 K Q N) (AltDiff.tS K (g2 K Q) N))) := by
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hdP.1
  have ps : ∀ i, YMChain.Pos K O (K.add K.one (K.neg (ys K P0 i))) := fun i => by
    have l := yle K O P0 hP0 hP1 0 i
    rw [Nat.zero_add] at l
    exact sub_pos K O _ P0 l hdP
  obtain ⟨M0, H0⟩ := th3_uni K O h1 h10 harch (ys K P0 0) (ps 0)
  obtain ⟨M1, H1⟩ := th3_uni K O h1 h10 harch (ys K P0 1) (ps 1)
  obtain ⟨M2, H2⟩ := th3_uni K O h1 h10 harch (ys K P0 2) (ps 2)
  obtain ⟨M3, H3⟩ := th3_uni K O h1 h10 harch (ys K P0 3) (ps 3)
  have hx0 := x_pos K O P0 hP0 hdP
  have g1000' := B2Box.pos_succ K O h1 h10 999
  have pinv' : YMChain.Pos K O (F.inv (cN K 1000)) := ⟨F.inv_pos _ g1000'.1 g1000'.2, OField.inv_ne K O F _ g1000'.2 h10⟩
  obtain ⟨MT, h5, HT⟩ := tail_uni K O h1 h10 harch P0 hP0 hdP _
    (B2Box.pos_mul K O _ _ pinv' (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hx0 hx0) (B2Box.pos_mul K O _ _ hx0 hx0)))
  refine ⟨MT + (M0 + (M1 + (M2 + M3))), Nat.le_trans h5 (Nat.le_add_right _ _), fun Q hQ hQP hx1 N hN => ?_⟩
  have hQ1 : O.le Q K.one := O.le_trans _ _ _ hQP hP1
  have hd := sub_pos K O Q P0 hQP hdP
  have u := yu K O Q hQ hQ1
  have hx : YMChain.Pos K O (K.add K.one (K.neg (K.mul Q Q))) := by
    have e : K.add K.one (K.neg (K.mul Q Q)) = K.add (K.mul Q (K.add K.one (K.neg Q))) (K.add K.one (K.neg Q)) := by lib_ring
    have p := O.mul_nonneg _ _ hQ hd.1
    rw [e]
    exact ⟨HeatGoodL.add_nn K O _ _ p hd.1, DiagRho.add_ne K O _ _ p hd.1 hd.2⟩
  -- lower bounds of the levels
  have l1 : O.le (cN K 9) (K.mul (cN K 10) (ys K Q 1)) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ hx1) (R2aAbs.leq K O _ _ ?_)
    show K.add K.one (K.neg (K.mul (K.add K.one (cN K 9)) (K.add K.one (K.neg (K.mul Q Q))))) = K.add (K.mul (K.add K.one (cN K 9)) (K.mul Q Q)) (K.neg (cN K 9))
    generalize cN K 9 = c
    lib_ring
  have l2 : O.le (cN K 81) (K.mul (cN K 100) (ys K Q 2)) := lowsq K O h1 9 10 _ l1
  have l3 : O.le (cN K 6561) (K.mul (cN K 10000) (ys K Q 3)) := lowsq K O h1 81 100 _ l2
  have l3' : O.le (cN K 656) (K.mul (cN K 1000) (ys K Q 3)) := conv K O h1 h10 6561 9999 656 1000 _ (by decide) l3
  have l4 : O.le (cN K 4) (K.mul (cN K 10) (ys K Q 4)) := by
    have a : O.le (cN K 65) (K.mul (cN K 100) (ys K Q 3)) := conv K O h1 h10 6561 9999 65 100 _ (by decide) l3
    exact conv K O h1 h10 (65 * 65) 9999 4 10 _ (by decide) (lowsq K O h1 65 100 _ a)
  have up : ∀ i j, i ≤ j → O.le (K.mul (cN K 1000) (ys K Q j)) (K.mul (cN K 1000) (ys K Q i)) := by
    intro i j h
    obtain ⟨d, e⟩ := VQChunk.le_ex h
    rw [e, K.mul_comm, K.mul_comm (cN K 1000)]
    exact O.mul_le_mul_right _ _ _ (yle K O Q hQ hQ1 i d) (B2Box.cN_nn K O h1 1000)
  have lo : ∀ i, i ≤ 3 → O.le (cN K 656) (K.mul (cN K 1000) (ys K Q i)) := fun i h => O.le_trans _ _ _ l3' (up i 3 h)
  have ym : ∀ i, O.le (ys K Q i) (ys K P0 i) := ys_mono K O Q P0 hQ hQP
  have H0 := H0 (ys K Q 0) (lo 0 (Nat.zero_le 3)) (ym 0)
  have H1 := H1 (ys K Q 1) (lo 1 (by decide)) (ym 1)
  have H2 := H2 (ys K Q 2) (lo 2 (by decide)) (ym 2)
  have H3 := H3 (ys K Q 3) (lo 3 (by decide)) (ym 3)
  -- δ = x⁴/1000
  have g1000 := B2Box.pos_succ K O h1 h10 999
  have px4 := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hx hx) (B2Box.pos_mul K O _ _ hx hx)
  have pinv : YMChain.Pos K O (F.inv (cN K 1000)) := ⟨F.inv_pos _ g1000.1 g1000.2, OField.inv_ne K O F _ g1000.2 h10⟩
  have pδ := B2Box.pos_mul K O _ _ pinv px4
  have eδ : K.mul (cN K 1000) (K.mul (F.inv (cN K 1000)) (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))))
      = K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) := by
    have i := F.mul_inv _ g1000.2
    generalize K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) = y
    generalize F.inv (cN K 1000) = v at i ⊢
    generalize cN K 1000 = c at i ⊢
    rw [show K.mul c (K.mul v y) = K.mul (K.mul c v) y by lib_ring, i, K.one_mul]
  have hT0 := N0CellC.mul_le_l K O _ _ _ pinv.1 (four_mono K O _ _ hx0.1 (x_mono K O Q P0 hQ hQP))
  have kT : MT ≤ N := Nat.le_trans (Nat.le_add_right _ _) hN
  have k' : M0 + (M1 + (M2 + M3)) ≤ N := Nat.le_trans (Nat.le_add_left _ _) hN
  have k0 : M0 ≤ N := Nat.le_trans (Nat.le_add_right _ _) k'
  have k'' : M1 + (M2 + M3) ≤ N := Nat.le_trans (Nat.le_add_left _ _) k'
  have k1 : M1 ≤ N := Nat.le_trans (Nat.le_add_right _ _) k''
  have k3' : M2 + M3 ≤ N := Nat.le_trans (Nat.le_add_left _ _) k''
  have k2 : M2 ≤ N := Nat.le_trans (Nat.le_add_right _ _) k3'
  have k3 : M3 ≤ N := Nat.le_trans (Nat.le_add_left _ _) k3'
  have N1 : 1 ≤ N := Nat.le_trans (Nat.le_trans (by decide) h5) kT
  have hT := O.le_trans _ _ _ (HT Q hQ hQP N kT) hT0
  have L := lv K O h1 h10 Q hQ hQ1 hx1 _ pδ.1 (R2aAbs.leq K O _ _ eδ) N N1 hT (H1 N k1) (H2 N k2) (H3 N k3) l4
  have C := chain K O h1 h10 _ _ _ _ _ _ L
  refine ⟨H0 N k0, C.2, ?_⟩
  -- the derivative
  have D := ThetaDeriv.dup_deriv K Q N
  have f2e : AltDiff.tS K (ThetaDup5.f2 K Q) N = th4 K (ys K Q 1) N :=
    ThetaBound.tS_ext K _ _ (fun c => (ThetaBound.pw_sq K Q (c * c)).symm) N
  have f2d : AltDiff.tS K (fun c => K.mul (cN K (2 * (c * c))) (pwR K Q (2 * (c * c)))) N = K.mul (cN K 2) (AltDiff.tS K (g2 K (ys K Q 1)) N) :=
    tS_smul K (g2 K (ys K Q 1)) _ _ (fun c => by
      show K.mul (cN K (2 * (c * c))) (pwR K Q (2 * (c * c))) = K.mul (cN K 2) (K.mul (cN K (c * c)) (pwR K (K.mul Q Q) (c * c)))
      rw [ThetaBound.pw_sq, SU2CharExp.cN_mul K 2 (c * c)]
      generalize cN K 2 = a
      generalize cN K (c * c) = b
      generalize pwR K Q (2 * (c * c)) = d
      lib_ring) N
  rw [f2e, f2d] at D
  have e : K.add (K.mul (th3 K Q N) (AltDiff.tS K (g2 K Q) N)) (K.mul (AltDiff.tU K (g2 K Q) N) (th4 K Q N))
      = K.add (K.mul (cN K 2) (K.mul (th4 K (ys K Q 1) N) (K.mul (cN K 2) (AltDiff.tS K (g2 K (ys K Q 1)) N)))) (ThetaDeriv.errD K Q N).2 := by
    refine D.trans ?_
    rw [show ∀ a b c : R, K.add (K.add (K.mul a b) (K.mul b a)) c = K.add (K.mul (cN K 2) (K.mul a b)) c from fun a b c => by
      show _ = K.add (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul a b)) c
      lib_ring]
  have V1n := ThetaDBound.tU_nn K O h1 (g2 K (ys K Q 1)) (g2_nn K O h1 _ (u 1).1) N
  have hD : B K O (K.mul (cN K 2) (AltDiff.tU K (g2 K (ys K Q 1)) N)) (K.mul (cN K 2) (AltDiff.tS K (g2 K (ys K Q 1)) N)) :=
    b_smul K O _ _ _ (B2Box.cN_nn K O h1 2) (tS_abs K O h1 _ (g2_nn K O h1 _ (u 1).1) N)
  have hE : B K O (K.mul (F.inv (cN K 1000)) (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))))
      (ThetaDeriv.errD K Q N).2 := by
    refine b_mono K O _ _ _ (ThetaDErr3.derr K O h1 Q hQ hQ1 N) ?_
    rw [N0CellC.sumN_const]
    exact err_le K O h1 Q Q _ hQ hQ1 hQ (O.le_refl _) N _ (n2 N) hT
  have hz : O.le (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul (ys K Q 1) (ys K Q 1)))) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ (ydec K O Q hQ hQ1 1)) (R2aAbs.leq K O _ _ ?_)
    show K.add (K.mul Q Q) (K.neg (K.mul (ys K Q 1) (ys K Q 1))) = _
    generalize K.mul (ys K Q 1) (ys K Q 1) = a
    lib_ring
  exact deriv K O h1 h10 _ _ _ _ _ _ _ _ _ _ _ _ hx hx1 pδ.1 (R2aAbs.leq K O _ _ eδ) hz (dd K O (ys K Q 1))
    (ThetaDBound.tU_nn K O h1 _ (g2_nn K O h1 Q hQ) N) V1n (var_le' K O h1 Q hQ hQ1 N) (var_le' K O h1 (ys K Q 1) (u 1).1 (u 1).2 N)
    hD hE e C.1 C.2 F

include h1 h10 harch F hP0 hdP in
/-- **the window facts for every Q ≤ P0 from one box on** -/
theorem wd_uni : ∃ R0, ∀ Q r s w, O.le Q P0 → VLrBaseB.Cx K O Q r s w → ∀ r', R0 ≤ r' → VLrBaseB.Wd K O Q s w r' := by
  have p6 := B2Box.pos_succ K O h1 h10 59999
  have p10 := B2Box.pos_succ K O h1 h10 9
  have hx0 := x_pos K O P0 hP0 hdP
  have w4 := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hx0 hx0) (B2Box.pos_mul K O _ _ hx0 hx0)
  have s3 := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hdP hdP) hdP
  have i6 : YMChain.Pos K O (F.inv (cN K 60000)) := ⟨F.inv_pos _ p6.1 p6.2, OField.inv_ne K O F _ p6.2 h10⟩
  have i10 : YMChain.Pos K O (F.inv (cN K 10)) := ⟨F.inv_pos _ p10.1 p10.2, OField.inv_ne K O F _ p10.2 h10⟩
  obtain ⟨M1, _, H1⟩ := th_uni K O h1 h10 harch F P0 hP0 hdP
  obtain ⟨M2, _, H2⟩ := tail_uni K O h1 h10 harch P0 hP0 hdP _ (B2Box.pos_mul K O _ _ w4 i6)
  obtain ⟨M3, _, H3⟩ := tail_uni K O h1 h10 harch P0 hP0 hdP _ (B2Box.pos_mul K O _ _ s3 i10)
  have sc : ∀ a T X : R, YMChain.Pos K O a → O.le T (K.mul X (F.inv a)) → O.le (K.mul a T) X := fun a T X ha h => by
    have m := O.mul_le_mul_right _ _ _ h ha.1
    have e := F.mul_inv a ha.2
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.mul_comm _ _)) (O.le_trans _ _ _ m (R2aAbs.leq K O _ _ ?_))
    rw [show K.mul (K.mul X (F.inv a)) a = K.mul X (K.mul a (F.inv a)) by lib_ring, e]
    lib_ring
  refine ⟨M1 + M2 + M3, fun Q r s w hQP C r' hr' => ?_⟩
  have hQ1 : O.le Q K.one := O.le_trans _ _ _ hQP (VThetaLo.le_of_sub_nn K O _ _ hdP.1)
  have xw : O.le (K.add K.one (K.neg (K.mul P0 P0))) w :=
    O.le_trans _ _ _ (x_mono K O Q P0 C.hQ hQP) (VLrBaseB.ctx K O h1 h10 Q r s w C).2.2.1
  have sd : O.le (K.add K.one (K.neg P0)) s := by
    have a := O.mul_nonneg _ _ C.hs.1 (UVRec.to_sub K O _ _ hQ1)
    have e : K.mul Q s = K.add K.one (K.neg Q) := by
      have t := C.hr
      rw [C.hrs] at t
      rw [← t]
      lib_ring
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a (UVRec.to_sub K O _ _ hQP)) ?_
    rw [show K.mul s (K.add K.one (K.neg Q)) = K.add s (K.neg (K.mul Q s)) by lib_ring, e]
    lib_ring
  have g1 : M1 ≤ r' := Nat.le_trans (Nat.le_trans (Nat.le_add_right M1 M2) (Nat.le_add_right _ M3)) hr'
  have g2 : M2 ≤ r' := Nat.le_trans (Nat.le_trans (Nat.le_add_left M2 M1) (Nat.le_add_right _ M3)) hr'
  have g3 : M3 ≤ r' := Nat.le_trans (Nat.le_add_left M3 (M1 + M2)) hr'
  have up : r' ≤ 2 * (r' + 1) + 1 := by
    rw [show 2 * (r' + 1) + 1 = r' + (r' + 3) by lib_nat]; exact Nat.le_add_right _ _
  have up2 : r' ≤ 2 * r' + 1 + 1 := by
    rw [show 2 * r' + 1 + 1 = r' + (r' + 2) by lib_nat]; exact Nat.le_add_right _ _
  refine ⟨fun N hN => H1 Q C.hQ hQP C.hx10 N (Nat.le_trans (Nat.le_trans g1 up) hN), ?_, ?_⟩
  · exact O.le_trans _ _ _ (sc _ _ _ p6 (H2 Q C.hQ hQP _ (Nat.le_trans g2 up))) (four_mono K O _ _ hx0.1 xw)
  · have t := VTailEv.cap K O h1 Q C.hQ hQ1 (2 * r' + 1 + 1) 1 ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)) (VGgTail.one_le _) (Nat.le_refl _)
    have e : K.mul (cN K 1) (pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1))) = pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)) := by
      show K.mul (K.add K.one K.zero) _ = _
      generalize pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)) = p
      lib_ring
    rw [e] at t
    refine O.le_trans _ _ _ (sc _ _ _ p10 (O.le_trans _ _ _ t (H3 Q C.hQ hQP _ (Nat.le_trans g3 up2)))) ?_
    exact MKDecFlow.mul_mono K O _ _ _ _ (O.mul_nonneg _ _ hdP.1 hdP.1) C.hs.1 (VTh3Lo.sq_mono K O _ _ hdP.1 sd) sd

end uni

end VThUni

#print axioms VThUni.sub_pos
#print axioms VThUni.ys_mono
#print axioms VThUni.tail_uni
#print axioms VThUni.scale2
#print axioms VThUni.th3_uni
#print axioms VThUni.th_uni
#print axioms VThUni.wd_uni
