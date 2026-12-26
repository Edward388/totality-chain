/-
  ym/PickSlope — T45, MK-start: a second slope that lies above the ratios z/m and still ends below the v-good threshold.
  The Wilson list has ratios about t/m.  A two-slope reference with second slope β must stay above them for all m up to the length of
  the list, and its last ratio must satisfy 2e² ≤ 1 − β².  Both are possible when β^(8M) is about 4^(−j) with j of the order log M:
    ceil, lvl    integer division and the level j of M, by search
    grow4        4^l (l+d) ≤ 4^(l+d) l for l ≥ 1
    nat_pick     the integers j = J+1 and q for every large M
    pick_slope   **for every Z ≥ 1 there is M1 such that every M ≥ M1 has β < 1, e with (β²)^(4M) ≤ e, 2e² ≤ 1 − β², 8Z (1−β) ≤ 1 and
                 z ≤ (β²)^(4i) (i + L + 2) for all i ≤ M, L ≥ Z, 4z ≤ Z**
  Valid in every ordered field, no Archimedean hypothesis.  Lean 4 core only, no axioms.
-/
import ym.HeatExp

namespace PickSlope

open YMChain LinkIntegral SU2Char

theorem mul_canc (c a b : Nat) (hc : 1 ≤ c) (h : c * a ≤ c * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr g => exact g
  | inl g =>
    have t := Nat.le_trans (Nat.mul_le_mul_left c g) h
    have u : c * b + 1 ≤ c * b := Nat.le_trans (Nat.add_le_add_left hc (c * b)) t
    exact absurd u (Nat.not_succ_le_self _)

theorem ceil (d : Nat) (hd : 1 ≤ d) : ∀ a, ∃ r, a ≤ (r + 1) * d ∧ r * d ≤ a
  | 0 => ⟨0, Nat.zero_le _, by rw [show 0 * d = 0 by lib_nat]; exact Nat.le_refl 0⟩
  | a + 1 => by
    obtain ⟨r, h1, h2⟩ := ceil d hd a
    cases Nat.lt_or_ge a ((r + 1) * d) with
    | inl g => exact ⟨r, g, Nat.le_succ_of_le h2⟩
    | inr g =>
      refine ⟨r + 1, ?_, Nat.le_succ_of_le g⟩
      rw [show (r + 1 + 1) * d = (r + 1) * d + d by lib_nat]
      exact Nat.add_le_add h1 hd

theorem lvl (Z M : Nat) : ∀ n j, 4 ^ j * Z ≤ M → M < 4 ^ (j + n) * Z → ∃ i, j ≤ i ∧ 4 ^ i * Z ≤ M ∧ M ≤ 4 ^ (i + 1) * Z
  | 0, j, h, g => absurd (Nat.le_trans g h) (Nat.not_succ_le_self _)
  | n + 1, j, h, g => by
    cases Nat.lt_or_ge M (4 ^ (j + 1) * Z) with
    | inl a => exact ⟨j, Nat.le_refl _, h, Nat.le_of_lt a⟩
    | inr a =>
      obtain ⟨i, h1, h2, h3⟩ := lvl Z M n (j + 1) a (by rw [show j + 1 + n = j + (n + 1) by lib_nat]; exact g)
      exact ⟨i, Nat.le_of_succ_le h1, h2, h3⟩

theorem sq_two (J : Nat) : 2 ^ J * 2 ^ J = 4 ^ J := FirstRowU.mul_pw 2 2 J

theorem sq4 (J : Nat) : (J + 1) * (J + 1) ≤ 4 ^ J := by
  rw [← sq_two]
  exact Nat.mul_le_mul (WindowLin.succ_pw J) (WindowLin.succ_pw J)

theorem lin4 (J : Nat) : J + 1 ≤ 4 ^ J := by
  refine Nat.le_trans ?_ (sq4 J)
  rw [show (J + 1) * (J + 1) = J + 1 + J * (J + 1) by lib_nat]
  exact Nat.le_add_right _ _

theorem grow4 (l d : Nat) (hl : 1 ≤ l) : 4 ^ l * (l + d) ≤ 4 ^ (l + d) * l := by
  rw [WilsonGoodAll.pw_add, show 4 ^ l * 4 ^ d * l = 4 ^ l * (4 ^ d * l) by lib_nat]
  refine Nat.mul_le_mul_left _ (Nat.le_trans ?_ (Nat.mul_le_mul (lin4 d) (Nat.le_refl l)))
  rw [show (d + 1) * l = l + d * l by lib_nat]
  have t := Nat.mul_le_mul_left d hl
  rw [Nat.mul_one] at t
  exact Nat.add_le_add_left t l

/-- **the integers** -/
theorem nat_pick (Z M : Nat) (hZ : 1 ≤ Z) (hM : 4 ^ (256 * Z + 4) * Z ≤ M) : ∃ J r, 4 * M ≤ (r + 1) * (J + 1) ∧ (r + 1) * J ≤ 4 * M ∧
    4 * (r + 1) ≤ 4 ^ J ∧ 4 * Z ≤ r + 1 ∧ ∀ l, 1 ≤ l → l ≤ J + 1 → 4 * Z * 4 ^ l ≤ l * (r + 1) := by
  obtain ⟨i, i1, i2, i3⟩ := lvl Z M M (256 * Z + 4) hM (by
    refine Nat.le_trans (lin4 M) ?_
    rw [WilsonGoodAll.pw_add]
    have a := Nat.mul_le_mul (Nat.mul_le_mul (LevelPick.one_pw 4 (by decide) (256 * Z + 4)) (Nat.le_refl (4 ^ M))) hZ
    rw [Nat.mul_one, Nat.one_mul] at a
    exact a)
  cases i with
  | zero => exact absurd i1 (Nat.not_succ_le_zero _)
  | succ J =>
    have J1 : 256 * Z + 3 ≤ J := Nat.le_of_succ_le_succ i1
    obtain ⟨r, r1, r2⟩ := ceil (J + 1) (Nat.succ_le_succ (Nat.zero_le J)) (4 * M)
    have P1 := lin4 J
    have P2 := sq4 J
    have low : 4 ^ J * (16 * Z) ≤ 4 * M := by
      rw [show 4 ^ J * (16 * Z) = 4 * (4 ^ J * 4 * Z) by lib_nat]
      exact Nat.mul_le_mul_left 4 i2
    have up : 4 * M ≤ 4 ^ J * (64 * Z) := by
      rw [show 4 ^ J * (64 * Z) = 4 * (4 ^ J * 4 * 4 * Z) by lib_nat]
      exact Nat.mul_le_mul_left 4 i3
    have pos : 1 ≤ J + 1 := Nat.succ_le_succ (Nat.zero_le J)
    have q4 : 4 * (r + 1) ≤ 4 ^ J := by
      apply mul_canc (J + 1) _ _ pos
      rw [show (J + 1) * (4 * (r + 1)) = 4 * (r * (J + 1)) + 4 * (J + 1) by lib_nat]
      have a := Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.le_trans r2 up)) (Nat.mul_le_mul_left 4 P1)
      refine Nat.le_trans a ?_
      rw [show 4 * (4 ^ J * (64 * Z)) + 4 * 4 ^ J = (256 * Z + 3 + 1) * 4 ^ J by lib_nat]
      exact Nat.mul_le_mul (Nat.succ_le_succ J1) (Nat.le_refl _)
    have Jr : J ≤ r := by
      cases Nat.lt_or_ge r J with
      | inr g => exact g
      | inl g =>
        have a := Nat.le_trans low (Nat.le_trans r1 (Nat.le_trans (Nat.mul_le_mul (Nat.le_succ_of_le g) (Nat.le_refl (J + 1))) P2))
        have b := Nat.mul_le_mul_left (4 ^ J) (show 2 ≤ 16 * Z from Nat.le_trans (by decide) (Nat.mul_le_mul_left 16 hZ))
        have c := Nat.le_trans b a
        have d : 4 ^ J + 1 ≤ 4 ^ J := by
          refine Nat.le_trans ?_ c
          rw [show 4 ^ J * 2 = 4 ^ J + 4 ^ J by lib_nat]
          exact Nat.add_le_add_left (Nat.le_trans pos P1) _
        exact absurd d (Nat.not_succ_le_self _)
    refine ⟨J, r, r1, ?_, q4, ?_, fun l l1 lJ => ?_⟩
    · refine Nat.le_trans ?_ r2
      rw [show (r + 1) * J = r * J + J by lib_nat, show r * (J + 1) = r * J + r by lib_nat]
      exact Nat.add_le_add_left Jr _
    · apply mul_canc (J + 1) _ _ pos
      rw [show (J + 1) * (r + 1) = (r + 1) * (J + 1) by lib_nat]
      refine Nat.le_trans ?_ (Nat.le_trans low r1)
      exact Nat.mul_le_mul P1 (Nat.mul_le_mul (show 4 ≤ 16 by decide) (Nat.le_refl Z))
    · apply mul_canc (J + 1) _ _ pos
      obtain ⟨d, hd⟩ := VQChunk.le_ex lJ
      have g := grow4 l d l1
      rw [← hd] at g
      have a := Nat.mul_le_mul_left (4 * Z) g
      have b := Nat.mul_le_mul_left l (Nat.le_trans low r1)
      rw [show (J + 1) * (4 * Z * 4 ^ l) = 4 * Z * (4 ^ l * (J + 1)) by lib_nat, show (J + 1) * (l * (r + 1)) = l * ((r + 1) * (J + 1)) by lib_nat]
      refine Nat.le_trans a (Nat.le_trans (Nat.le_of_eq ?_) b)
      show 4 * Z * (4 ^ J * 4 * l) = _
      lib_nat

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **the second slope** -/
theorem pick_slope (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Z : Nat) (hZ : 1 ≤ Z) : ∃ M1, ∀ M, M1 ≤ M → ∃ β e,
    YMChain.Pos K O β ∧ O.le β K.one ∧ O.le (K.mul (cN K (8 * Z)) (K.add K.one (K.neg β))) K.one ∧ O.le (pwR K (K.mul β β) (4 * M)) e ∧
    O.le (K.add (K.mul e e) (K.mul e e)) (K.add K.one (K.neg (K.mul β β))) ∧
    ∀ i L z, i ≤ M → Z ≤ L → 4 * z ≤ Z → O.le (cN K z) (K.mul (pwR K (K.mul β β) (4 * i)) (cN K (i + L + 2))) := by
  refine ⟨4 ^ (256 * Z + 4) * Z, fun M hM => ?_⟩
  obtain ⟨J, r, n1, n2, n3, n4, n5⟩ := nat_pick Z M hZ hM
  have p1 : YMChain.Pos K O K.one := ⟨h1, h10⟩
  have p2 := B2Box.pos_succ K O h1 h10 1
  obtain ⟨h, hh, e2⟩ := HeatLowPf.pdiv K O h10 F K.one (cN K 2) p1 p2
  have eh : K.add h h = K.one := by
    rw [← e2]
    show _ = K.mul (K.add K.one (K.add K.one K.zero)) h
    lib_ring
  have pq := SU2CharExp.pos_of_ge_one K O h1 h10 (2 * (r + 1)) (Nat.mul_le_mul (show 1 ≤ 2 by decide) (Nat.succ_le_succ (Nat.zero_le r)))
  obtain ⟨x, hx, ex⟩ := HeatLowPf.pdiv K O h10 F K.one (cN K (2 * (r + 1))) p1 pq
  -- x ≤ h
  have xh : O.le x h := by
    have t := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 2 (2 * (r + 1)) (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le r)))) hx.1
    rw [ex] at t
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p2
    refine O.le_trans _ _ _ (UVRec.to_sub K O _ _ t) (R2aAbs.leq K O _ _ ?_)
    generalize cN K 2 = c at e2 ⊢
    rw [show K.mul c (K.add h (K.neg x)) = K.add (K.mul c h) (K.neg (K.mul c x)) by lib_ring, e2]
  obtain ⟨β, hβe⟩ : ∃ β, β = K.add K.one (K.neg x) := ⟨_, rfl⟩
  have hx' : K.add K.one (K.neg β) = x := by rw [hβe]; lib_ring
  have hβh : O.le h β := UVRec.of_cert K O _ _ _ (UVRec.to_sub K O _ _ xh) (by rw [hβe, ← eh]; lib_ring)
  have hβ : YMChain.Pos K O β := ⟨O.le_trans _ _ _ hh.1 hβh, fun z => hh.2 (O.le_antisymm _ _ (by rw [← z]; exact hβh) hh.1)⟩
  have hβ1 : O.le β K.one := UVRec.of_cert K O _ _ _ hx.1 hx'
  have lo : O.le h (pwR K β (r + 1)) := HeatExp.half_b K O h1 h hh.1 eh β hβ.1 hβ1 (r + 1) (by rw [hx', ex]; exact O.le_refl _)
  have hi : O.le (pwR K β (2 * (r + 1))) h := by
    have t := N0Box.pw_inv K O h1 β hβ.1 hβ1 (2 * (r + 1))
    rw [hx', ex] at t
    refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hh.1 (UVRec.to_sub K O _ _ t)) ?_
    generalize pwR K β (2 * (r + 1)) = v
    have z : K.mul v (K.add K.one (K.neg (K.add h h))) = K.zero := by rw [eh]; lib_ring
    refine Eq.trans (b := K.add (K.mul h (K.add K.one (K.neg (K.mul v (K.add K.one K.one))))) (K.neg (K.mul v (K.add K.one (K.neg (K.add h h)))))) (by lib_ring) (by rw [z]; lib_ring)
  have hn := fun k => ThetaDup5.pw_nn K O h hh.1 h1 k
  have h4 : ∀ k, K.mul (cN K (4 ^ k)) (pwR K h (2 * k)) = K.one := fun k => by
    rw [← TwoSlopeTail.pw_sq K h k, UpperRat.pw_c, ← GKS2.pwR_mul,
      show K.mul (cN K 4) (K.mul h h) = K.mul (K.mul (cN K 2) h) (K.mul (cN K 2) h) by
        rw [show cN K 4 = K.mul (cN K 2) (cN K 2) from SU2CharExp.cN_mul K 2 2]; lib_ring, e2, K.one_mul]
    exact LinkIntegral.pw_one' K k
  refine ⟨β, pwR K h J, hβ, hβ1, ?_, ?_, ?_, fun i L z hi' hL hz => ?_⟩
  · rw [hx']
    have t := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 (8 * Z) (2 * (r + 1)) (by
      rw [show 8 * Z = 2 * (4 * Z) by lib_nat]
      exact Nat.mul_le_mul_left 2 n4)) hx.1
    rw [ex] at t
    exact t
  · rw [TwoSlopeTail.pw_sq K β (4 * M)]
    refine O.le_trans _ _ _ (ConeBound.pw_anti K O h1 β hβ.1 hβ1 _ (2 * (r + 1) * J) (by
      rw [show 2 * (r + 1) * J = 2 * ((r + 1) * J) by lib_nat]
      exact Nat.mul_le_mul_left 2 n2)) ?_
    rw [← WindowLin.pw_pw K β (2 * (r + 1)) J]
    exact TuranAll.pw_mono K O h1 _ _ (ThetaDup5.pw_nn K O β hβ.1 h1 _) hi J
  · refine O.le_trans _ _ _ ?_ (WindowLin.one_sq K O β hβ.1 hβ1)
    rw [hx']
    have t := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ n3) (hn (2 * J))
    rw [h4 J] at t
    refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hx.1 (UVRec.to_sub K O _ _ t)) ?_
    rw [show 4 * (r + 1) = 2 * (2 * (r + 1)) by lib_nat, SU2CharExp.cN_mul K 2 (2 * (r + 1)), show 2 * J = J + J by lib_nat, GKS.pwR_add]
    generalize pwR K h J = v
    generalize cN K (2 * (r + 1)) = q at ex ⊢
    have z : K.mul (K.mul (K.add K.one K.one) (K.mul v v)) (K.add K.one (K.neg (K.mul q x))) = K.zero := by rw [ex]; lib_ring
    refine Eq.trans (b := K.add (K.mul x (K.add K.one (K.neg (K.mul (K.mul (cN K 2) q) (K.mul v v)))))
      (K.neg (K.mul (K.mul (K.add K.one K.one) (K.mul v v)) (K.add K.one (K.neg (K.mul q x)))))) ?_ (by rw [z]; lib_ring)
    show _ = K.add (K.mul x (K.add K.one (K.neg (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) q) (K.mul v v))))) _
    lib_ring
  · obtain ⟨l, l1, l2⟩ := ceil (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) (4 * i)
    have lJ : l ≤ J + 1 := by
      apply mul_canc (r + 1) _ _ (Nat.succ_le_succ (Nat.zero_le r))
      rw [show (r + 1) * l = l * (r + 1) by lib_nat]
      exact Nat.le_trans l2 (Nat.le_trans (Nat.mul_le_mul_left 4 hi') n1)
    have nat : z * 4 ^ (l + 1) ≤ i + L + 2 := by
      cases l with
      | zero =>
        refine Nat.le_trans ?_ (Nat.le_add_right _ 2)
        refine Nat.le_trans ?_ (Nat.le_add_left _ i)
        rw [show z * 4 ^ (0 + 1) = 4 * z by show z * (1 * 4) = 4 * z; lib_nat]
        exact Nat.le_trans hz hL
      | succ l =>
        refine Nat.le_trans ?_ (Nat.le_add_right _ 2)
        refine Nat.le_trans ?_ (Nat.le_add_right _ L)
        apply mul_canc 4 _ _ (by decide)
        refine Nat.le_trans ?_ (Nat.le_trans (n5 (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) lJ) l2)
        show 4 * (z * (4 ^ (l + 1) * 4)) ≤ _
        rw [show 4 * (z * (4 ^ (l + 1) * 4)) = 4 * (4 * z) * 4 ^ (l + 1) by lib_nat]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hz) (Nat.le_refl _)
    have b : O.le (pwR K h (2 * (l + 1))) (pwR K (K.mul β β) (4 * i)) := by
      rw [TwoSlopeTail.pw_sq K β (4 * i)]
      refine O.le_trans _ _ _ (TuranAll.pw_mono K O h1 _ _ hh.1 lo (2 * (l + 1))) ?_
      rw [WindowLin.pw_pw]
      refine ConeBound.pw_anti K O h1 β hβ.1 hβ1 _ _ ?_
      rw [show (r + 1) * (2 * (l + 1)) = 2 * ((l + 1) * (r + 1)) by lib_nat]
      exact Nat.mul_le_mul_left 2 l1
    have c := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (i + L + 2)) (UVRec.to_sub K O _ _ b)
    have d := O.mul_nonneg _ _ (hn (2 * (l + 1))) (UVRec.to_sub K O _ _ (GaussMom.cN_mono K O h1 _ _ nat))
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ c d) ?_
    have e := h4 (l + 1)
    rw [SU2CharExp.cN_mul K z]
    generalize pwR K h (2 * (l + 1)) = v at e ⊢
    generalize cN K (4 ^ (l + 1)) = g at e ⊢
    generalize pwR K (K.mul β β) (4 * i) = w
    generalize cN K (i + L + 2) = m
    generalize cN K z = u
    have y : K.mul u (K.add K.one (K.neg (K.mul g v))) = K.zero := by rw [e]; lib_ring
    refine Eq.trans (b := K.add (K.add (K.mul m (K.add w (K.neg v))) (K.mul v (K.add m (K.neg (K.mul u g))))) (K.neg (K.mul u (K.add K.one (K.neg (K.mul g v))))))
      (by lib_ring) (by rw [y]; lib_ring)

end PickSlope

#print axioms PickSlope.ceil
#print axioms PickSlope.lvl
#print axioms PickSlope.grow4
#print axioms PickSlope.nat_pick
#print axioms PickSlope.pick_slope
