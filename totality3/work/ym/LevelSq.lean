/-
  ym/LevelSq — T45, MK-start: the reference of the Wilson list with a rational base that is a square.
  The row law of a heat product (ym/UpperRat) uses the square root of the base of the list.  So the choice of ym/LevelPick is made
  again with the base Q², Q = 1 − 1/(2g²), g = 8T(4T+1); the inequality D (1 − Q²) ≤ 1 with D = g² replaces the equality used there:
    ratio_le2   ym/HeatCut.ratio_le from D (1 − P) ≤ 1
    pick        the first level for the powers of Q
    ref_sq      **for every T ≥ 1: Q = a/(a+1) and a level S = 64(V+1) such that the cut heat list of base Q² with S terms is v-good and
                the cut Wilson list, β = 2t, t ≤ T, lies below it in ratio order**, for every truncation from 8T² + 1 on
  Lean 4 core only, no axioms.
-/
import ym.LevelPick

namespace LevelSq

open YMChain LinkIntegral SU2Char HeatPair MonoRef

/-- the test -/
def Low (g a V : Nat) : Prop := 2 * g * a ^ (256 * V + 254) ≤ (a + 1) ^ (256 * V + 254)

theorem search (g a : Nat) : ∀ n, Low g a n → ∃ V, Low g a V ∧ (V = 0 ∨ ∃ W, V = W + 1 ∧
    (a + 1) ^ (256 * W + 254) ≤ 2 * g * a ^ (256 * W + 254))
  | 0, h => ⟨0, h, Or.inl rfl⟩
  | n + 1, h => by
    cases Nat.lt_or_ge ((a + 1) ^ (256 * n + 254)) (2 * g * a ^ (256 * n + 254)) with
    | inl l => exact ⟨n + 1, h, Or.inr ⟨n, rfl, Nat.le_of_lt l⟩⟩
    | inr l => exact search g a n l


/-- **the first level** -/
theorem pick (g a : Nat) (hg : 20 ≤ g) (ha : a + 1 = 2 * (g * g)) : ∃ W, Low g a (W + 1) ∧
    (a + 1) ^ (256 * W + 254) ≤ 2 * g * a ^ (256 * W + 254) ∧ g * g ≤ 256 * (W + 1) + 254 := by
  have g1 : 1 ≤ g := Nat.le_trans (by decide) hg
  have gg : 1 ≤ g * g := Nat.mul_le_mul g1 g1
  have a1 : 1 ≤ a := by
    have h : 2 ≤ a + 1 := by rw [ha]; exact Nat.mul_le_mul (Nat.le_refl 2) gg
    exact Nat.le_of_succ_le_succ h
  have ex : Low g a (2 * g * a) := by
    apply LevelPick.pos_mul_le a _ _ a1
    have b := LevelPick.bern_nat a (256 * (2 * g * a) + 254)
    refine Nat.le_trans ?_ b
    have k : 2 * g * a ≤ a + (256 * (2 * g * a) + 254) := by
      rw [show a + (256 * (2 * g * a) + 254) = 2 * g * a + (a + 255 * (2 * g * a) + 254) by lib_nat]
      exact Nat.le_add_right _ _
    have m := Nat.mul_le_mul (Nat.le_refl (a ^ (256 * (2 * g * a) + 254))) k
    generalize a ^ (256 * (2 * g * a) + 254) = x at m ⊢
    rw [show a * (2 * g * x) = x * (2 * g * a) by lib_nat]
    exact m
  have low : ∀ V, Low g a V → g * g ≤ 256 * V + 254 := fun V h => by
    have l := LevelPick.low_nat a (256 * V + 254)
    have h' : 2 * g * a ^ (256 * V + 254) ≤ (a + 1) ^ (256 * V + 254) := h
    have xp := LevelPick.one_pw (a + 1) (Nat.succ_le_succ (Nat.zero_le a)) (256 * V + 254)
    generalize (a + 1) ^ (256 * V + 254) = x at l h' xp
    generalize a ^ (256 * V + 254) = y at l h'
    have s1 := Nat.mul_le_mul (Nat.le_refl (2 * g)) l
    have s2 := Nat.mul_le_mul h' (Nat.le_refl (a + 1))
    have s3 : x * (2 * g * (a + 1)) ≤ x * ((a + 1) + 2 * g * (256 * V + 254)) := by
      rw [show x * (2 * g * (a + 1)) = 2 * g * (x * (a + 1)) by lib_nat]
      refine Nat.le_trans s1 ?_
      rw [show 2 * g * (y * (a + 1) + (256 * V + 254) * x) = 2 * g * y * (a + 1) + 2 * g * (256 * V + 254) * x by lib_nat,
        show x * (a + 1 + 2 * g * (256 * V + 254)) = x * (a + 1) + 2 * g * (256 * V + 254) * x by lib_nat]
      exact Nat.add_le_add_right s2 _
    have s4 := LevelPick.pos_mul_le x _ _ xp s3
    rw [ha] at s4
    apply LevelPick.pos_mul_le (2 * g) _ _ (Nat.mul_le_mul (show 1 ≤ 2 by decide) g1)
    have s5 : 2 * (g * g) + 2 * g * (g * g) ≤ 2 * (g * g) + 2 * g * (256 * V + 254) := by
      refine Nat.le_trans ?_ s4
      have e : 2 * g * (2 * (g * g)) = 2 * g * (g * g) + g * (2 * (g * g)) := by lib_nat
      rw [e, Nat.add_comm]
      have f := Nat.mul_le_mul g1 (Nat.le_refl (2 * (g * g)))
      rw [Nat.one_mul] at f
      exact Nat.add_le_add_left f _
    exact LevelPick.pos_add_le _ _ _ s5
  obtain ⟨V, hV, c⟩ := search g a _ ex
  cases c with
  | inl z =>
    subst z
    have b := low 0 hV
    have b2 : 20 * 20 ≤ g * g := Nat.mul_le_mul hg hg
    exact absurd (Nat.le_trans b2 b) (by decide)
  | inr z =>
    obtain ⟨W, e, hW⟩ := z
    subst e
    exact ⟨W, hV, hW, low _ hV⟩


variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **the ratio of consecutive Wilson coefficients against the heat ratio** -/
theorem ratio_le2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (T Y i : Nat)
    (htT : O.le t (cN K T)) (hY : 1 ≤ Y) (hy : O.le (K.mul t t) (cN K Y)) (ht : O.le (K.add t t) (cN K (8 * Y + i + 2)))
    (P : R) (hP : O.le K.zero P) (hP1 : O.le P K.one) (D G : Nat) (hD : O.le (K.mul (cN K D) (K.add K.one (K.neg P))) K.one) (hG1 : 1 ≤ G)
    (hG : 2 * (T * (4 * T + 1) * G) ≤ D) (m : Nat) (hm : O.le K.one (K.mul (cN K G) (pwR K P (m + m + 3)))) :
    O.le (WilsonTuranF.A K O F t (m + 1) (8 * Y + i + 1)) (K.mul (pwR K P (m + m + 3)) (WilsonTuranF.A K O F t m (8 * Y + i + 1))) := by
  have n0 := WilsonFar.A_nn K O F h1 h10 t ht0 m (8 * Y + i + 1)
  have n1 := WilsonFar.A_nn K O F h1 h10 t ht0 (m + 1) (8 * Y + i + 1)
  have pn := AreaLower.pw_nn K O P hP h1 (m + m + 3)
  cases Nat.lt_or_ge D ((m + m + 3) * (4 * T + 1)) with
  | inr h =>
    -- small index: the uniform factor
    have s := WilsonStrict.strict_T K O F h1 h10 t ht0 htne T Y i m htT hY hy ht
    have b := Bern.bern_lo K O h1 P hP hP1 (m + m + 3)
    have c := SU2CharExp.cN_mono K O h1 _ _ h
    rw [SU2CharExp.cN_mul] at c
    have d0 := UVRec.to_sub K O _ _ hP1
    have q : cN K (4 * T + 1) = K.add (K.mul (cN K 4) (cN K T)) K.one := by rw [cN_add, SU2CharExp.cN_mul, SU2CharExp.cN_one]
    have p : YMChain.Pos K O (cN K (4 * T + 1)) := SU2CharExp.pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _))
    have w1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ p.1 n0) (UVRec.to_sub K O _ _ b)
    have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ d0 n0) (UVRec.to_sub K O _ _ c)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ s) w1) w2) (O.mul_nonneg _ _ n0 (UVRec.to_sub K O _ _ hD))) (TripleE.le_of_eq' K O _ _ ?_)
    rw [q]
    generalize WilsonTuranF.A K O F t (m + 1) (8 * Y + i + 1) = a1
    generalize WilsonTuranF.A K O F t m (8 * Y + i + 1) = a0
    generalize pwR K P (m + m + 3) = x
    generalize cN K (m + m + 3) = n
    generalize K.mul (cN K 4) (cN K T) = u
    generalize K.add K.one (K.neg P) = δ
    generalize cN K D = dd
    lib_ring
  | inl h =>
    -- large index: t/(m+2)
    have r := WilsonGood.A_ratio K O F h1 h10 t ht0 m (8 * Y + i + 1)
    have nat : T * G ≤ m + 2 := by
      have a : 2 * (T * (4 * T + 1) * G) ≤ (m + 2 + (m + 2)) * (4 * T + 1) :=
        Nat.le_trans hG (Nat.le_trans (Nat.le_of_lt h) (Nat.mul_le_mul (Nat.le_succ (m + m + 3) |> fun z => by
          rw [show m + 2 + (m + 2) = m + m + 3 + 1 by lib_nat]; exact z) (Nat.le_refl _)))
      rw [show 2 * (T * (4 * T + 1) * G) = (T * G) * (2 * (4 * T + 1)) by lib_nat,
        show (m + 2 + (m + 2)) * (4 * T + 1) = (m + 2) * (2 * (4 * T + 1)) by lib_nat] at a
      cases Nat.lt_or_ge (m + 2) (T * G) with
      | inr g => exact g
      | inl g =>
        have b := Nat.mul_le_mul g (Nat.le_refl (2 * (4 * T + 1)))
        rw [show (m + 2).succ * (2 * (4 * T + 1)) = (m + 2) * (2 * (4 * T + 1)) + (8 * T + 1) + 1 by
          show (m + 2 + 1) * (2 * (4 * T + 1)) = _
          lib_nat] at b
        have c := Nat.le_trans b a
        exact absurd (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right ((m + 2) * (2 * (4 * T + 1))) (8 * T + 1))) c) (Nat.not_succ_le_self _)
    have c := SU2CharExp.cN_mono K O h1 _ _ nat
    rw [SU2CharExp.cN_mul] at c
    have p : YMChain.Pos K O (cN K (m + 2)) := SU2CharExp.pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _))
    have w1 := O.mul_nonneg _ _ n0 (UVRec.to_sub K O _ _ htT)
    have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 T) n0) (UVRec.to_sub K O _ _ hm)
    have w3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pn n0) (UVRec.to_sub K O _ _ c)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ r) w1) w2) w3)
      (TripleE.le_of_eq' K O _ _ ?_)
    generalize WilsonTuranF.A K O F t (m + 1) (8 * Y + i + 1) = a1
    generalize WilsonTuranF.A K O F t m (8 * Y + i + 1) = a0
    generalize pwR K P (m + m + 3) = x
    generalize cN K (m + 2) = n
    generalize cN K T = u
    generalize cN K G = g
    lib_ring


theorem quad (x : Nat) : x + x + 3 + (x + x + 3) = 4 * x + 6 := by lib_nat
theorem lin4 (c d y : Nat) : 4 * (c * y + d) + 6 = 4 * c * y + (4 * d + 6) := by lib_nat
theorem swap3 (u b c : Nat) : u + b + c = u + c + b := by lib_nat

/-- the exponent at the end of the list; the large literals are only evaluated, never expanded -/
theorem exp_end (y : Nat) : 64 * y + 62 + (64 * y + 62) + 3 + (64 * y + 62 + (64 * y + 62) + 3) = 256 * y + 254 :=
  (quad (64 * y + 62)).trans (lin4 64 62 y)

theorem exp_succ (W : Nat) : 256 * (W + 1) + 254 = 256 * W + 254 + 256 := swap3 (256 * W) 256 254

/-- D (1 − Q) = 1 and 2n ≤ D give 1 ≤ 2 Qⁿ -/
theorem half_pw (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (hd : O.le K.zero (K.add K.one (K.neg Q)))
    (D n : Nat) (hD : K.mul (cN K D) (K.add K.one (K.neg Q)) = K.one) (c : 2 * n ≤ D) :
    O.le K.one (K.mul (cN K 2) (pwR K Q n)) := by
  have e2 : cN K 2 = K.add K.one K.one := by
    show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
    lib_ring
  have b := Bern.bern_lo K O h1 Q hQ hQ1 n
  have c' := SU2CharExp.cN_mono K O h1 _ _ c
  rw [SU2CharExp.cN_mul] at c'
  have w1 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (UVRec.to_sub K O _ _ b)
  have w2 := O.mul_nonneg _ _ hd (UVRec.to_sub K O _ _ c')
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ w1 w2) ?_
  rw [e2]
  generalize K.add K.one (K.neg Q) = δ at hD ⊢
  generalize cN K D = d at hD ⊢
  generalize cN K n = m
  generalize pwR K Q n = x
  rw [show K.mul δ (K.add d (K.neg (K.mul (K.add K.one K.one) m))) = K.add (K.mul d δ) (K.neg (K.mul δ (K.mul (K.add K.one K.one) m))) by lib_ring, hD]
  lib_ring

/-- **the reference of the Wilson list with a square base** -/
theorem ref_sq (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (T : Nat) (hT : 1 ≤ T) : ∃ (Q : R) (a V : Nat),
    a + 1 = 2 * ((8 * T * (4 * T + 1)) * (8 * T * (4 * T + 1))) ∧ K.mul Q (cN K (a + 1)) = cN K a ∧ YMChain.Pos K O Q ∧
    YMChain.Pos K O (K.add K.one (K.neg Q)) ∧ (8 * T * (4 * T + 1)) * (8 * T * (4 * T + 1)) ≤ 256 * V + 254 ∧
    L1Full.Good K O (refL K (HeatCut.r0 K (K.mul Q Q)) (fun _ => K.mul (K.mul Q Q) (K.mul Q Q)) (64 * V + 61)) ∧
    (∀ m, m < 64 * V + 61 + 2 → O.le K.one (K.mul (cN K (4 * (8 * T * (4 * T + 1)))) (pwR K (K.mul Q Q) (m + m + 3)))) ∧
    ∀ (t : R) (K' : Nat), O.le K.zero t → t ≠ K.zero → O.le t (cN K T) → 8 * (T * T) + 1 ≤ K' →
      FlowCmp.Below K O (WilsonCone.wl K O F t (K' + 1) (64 * V + 61 + 3)) (refL K (HeatCut.r0 K (K.mul Q Q)) (fun _ => K.mul (K.mul Q Q) (K.mul Q Q)) (64 * V + 61)) := by
  have hg : 20 ≤ 8 * T * (4 * T + 1) :=
    Nat.le_trans (show 20 ≤ 8 * 1 * (4 * 1 + 1) by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) hT) (Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_refl 4) hT)))
  generalize hgg : 8 * T * (4 * T + 1) = g at hg ⊢
  have g1 : 1 ≤ g := Nat.le_trans (by decide) hg
  have gg : 20 * 20 ≤ g * g := Nat.mul_le_mul hg hg
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 2 * (g * g) := by
    cases hh : 2 * (g * g) with
    | zero =>
      have c : 2 * (20 * 20) ≤ 2 * (g * g) := Nat.mul_le_mul (Nat.le_refl 2) gg
      rw [hh] at c
      exact absurd c (by decide)
    | succ a => exact ⟨a, rfl⟩
  obtain ⟨W, hV, hW, hs⟩ := pick g a hg ha
  have pD : YMChain.Pos K O (cN K (a + 1)) := SU2CharExp.pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _))
  have a1 : 1 ≤ a := by
    have c : 2 * (20 * 20) ≤ a + 1 := by rw [ha]; exact Nat.mul_le_mul (Nat.le_refl 2) gg
    exact Nat.le_of_succ_le_succ (Nat.le_trans (by decide) c)
  have pa : YMChain.Pos K O (cN K a) := SU2CharExp.pos_of_ge_one K O h1 h10 _ a1
  have pi : YMChain.Pos K O (F.inv (cN K (a + 1))) := ⟨F.inv_pos _ pD.1 pD.2, OField.inv_ne K O F _ pD.2 h10⟩
  have ei := F.mul_inv _ pD.2
  have hQ : YMChain.Pos K O (K.mul (cN K a) (F.inv (cN K (a + 1)))) := B2Box.pos_mul K O _ _ pa pi
  have hd : K.add K.one (K.neg (K.mul (cN K a) (F.inv (cN K (a + 1))))) = F.inv (cN K (a + 1)) := by
    rw [cN_add, SU2CharExp.cN_one] at ei ⊢
    generalize F.inv (K.add (cN K a) K.one) = i at ei ⊢
    generalize cN K a = x at ei ⊢
    rw [← ei]
    lib_ring
  have hc : K.mul (cN K (a + 1)) (K.mul (cN K a) (F.inv (cN K (a + 1)))) = cN K a := by
    rw [show K.mul (cN K (a + 1)) (K.mul (cN K a) (F.inv (cN K (a + 1)))) = K.mul (cN K a) (K.mul (cN K (a + 1)) (F.inv (cN K (a + 1)))) by lib_ring, ei]
    lib_ring
  generalize K.mul (cN K a) (F.inv (cN K (a + 1))) = Q at hQ hd hc
  have hdp : YMChain.Pos K O (K.add K.one (K.neg Q)) := by rw [hd]; exact pi
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hdp.1
  have hD : K.mul (cN K (a + 1)) (K.add K.one (K.neg Q)) = K.one := by rw [hd]; exact ei
  have hP : YMChain.Pos K O (K.mul Q Q) := B2Box.pos_mul K O _ _ hQ hQ
  have hP1 : O.le (K.mul Q Q) K.one :=
    UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ hQ.1 hdp.1) hdp.1) (by lib_ring)
  have sq : ∀ k, pwR K (K.mul Q Q) k = pwR K Q (k + k) := fun k => by
    rw [GKS.pwR_add, GKS2.pwR_mul]
  have tr := LevelPick.pw_tr K Q a hc
  have pwp : ∀ k, YMChain.Pos K O (cN K ((a + 1) ^ k)) := fun k =>
    SU2CharExp.pos_of_ge_one K O h1 h10 _ (LevelPick.one_pw (a + 1) (Nat.succ_le_succ (Nat.zero_le a)) k)
  have rlast : O.le (K.mul (cN K (2 * g)) (pwR K Q (256 * (W + 1) + 254))) K.one := by
    have h := SU2CharExp.cN_mono K O h1 _ _ hV
    rw [SU2CharExp.cN_mul K (2 * g), ← tr] at h
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ (pwp (256 * (W + 1) + 254))
    exact O.le_trans _ _ _ (UVRec.to_sub K O _ _ h) (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have rprev : O.le K.one (K.mul (cN K (2 * g)) (pwR K Q (256 * W + 254))) := by
    have h := SU2CharExp.cN_mono K O h1 _ _ hW
    rw [SU2CharExp.cN_mul K (2 * g), ← tr] at h
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ (pwp (256 * W + 254))
    exact O.le_trans _ _ _ (UVRec.to_sub K O _ _ h) (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have e2 : cN K 2 = K.add K.one K.one := by
    show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
    lib_ring
  have half : O.le K.one (K.mul (cN K 2) (pwR K Q 256)) := by
    refine half_pw K O h1 Q hQ.1 hQ1 hdp.1 (a + 1) 256 hD ?_
    rw [ha]
    exact Nat.le_trans (by decide) (Nat.mul_le_mul (Nat.le_refl 2) gg)
  have all : ∀ m, m < 64 * (W + 1) + 61 + 2 → O.le K.one (K.mul (cN K (4 * g)) (pwR K (K.mul Q Q) (m + m + 3))) := fun m hm => by
    rw [sq]
    have le : m + m + 3 + (m + m + 3) ≤ 256 * W + 254 + 256 := by
      have h := Nat.le_of_lt_succ hm
      have h2 := Nat.add_le_add_right (Nat.add_le_add h h) 3
      have h3 := Nat.add_le_add h2 h2
      exact Nat.le_trans h3 (Nat.le_of_eq ((exp_end (W + 1)).trans (exp_succ W)))
    obtain ⟨c, hc'⟩ := ConcHalf.le_ex _ _ le
    have an := FlowAll.pw_anti K O h1 Q hQ.1 hQ1 (m + m + 3 + (m + m + 3)) c
    rw [← hc', GKS.pwR_add K Q (256 * W + 254) 256] at an
    have gn := B2Box.cN_nn K O h1 (4 * g)
    have w1 := O.mul_nonneg _ _ gn (UVRec.to_sub K O _ _ an)
    have w2 := UVRec.to_sub K O _ _ rprev
    have w3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (2 * g)) (AreaLower.pw_nn K O Q hQ.1 h1 (256 * W + 254))) (UVRec.to_sub K O _ _ half)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ w1 w2) w3) ?_
    rw [show 4 * g = 2 * g * 2 by lib_nat, SU2CharExp.cN_mul K (2 * g) 2]
    generalize pwR K Q (m + m + 3 + (m + m + 3)) = x
    generalize pwR K Q (256 * W + 254) = y
    generalize pwR K Q 256 = z
    generalize cN K (2 * g) = c
    generalize cN K 2 = d
    lib_ring
  have good : L1Full.Good K O (refL K (HeatCut.r0 K (K.mul Q Q)) (fun _ => K.mul (K.mul Q Q) (K.mul Q Q)) (64 * (W + 1) + 61)) := by
    refine HeatCut.cut_good K O F h1 h10 (K.mul Q Q) hP hP1 (64 * (W + 1) + 60) ?_
    rw [sq, show 64 * (W + 1) + 60 + 2 + (64 * (W + 1) + 60 + 2) + 3 + (64 * (W + 1) + 60 + 2 + (64 * (W + 1) + 60 + 2) + 3) = 256 * (W + 1) + 254 from exp_end (W + 1)]
    have rn := AreaLower.pw_nn K O Q hQ.1 h1 (256 * (W + 1) + 254)
    generalize pwR K Q (256 * (W + 1) + 254) = r at rlast rn ⊢
    have gn := B2Box.cN_nn K O h1 (2 * g)
    have p2 : YMChain.Pos K O (K.mul (cN K 2) (cN K (a + 1))) := B2Box.pos_mul K O _ _ (SU2CharExp.pos_of_ge_one K O h1 h10 2 (by decide)) pD
    have e : cN K (a + 1) = K.mul (cN K 2) (K.mul (cN K g) (cN K g)) := by rw [ha, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
    have e' : cN K (2 * g) = K.mul (cN K 2) (cN K g) := SU2CharExp.cN_mul K 2 g
    have w1 := UVRec.to_sub K O _ _ rlast
    have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ gn rn) w1
    -- 1 − Q⁴ = (1 − Q) + Q (1 − Q)(1 + Q + Q²)
    have w3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ p2.1 hQ.1) hdp.1)
      (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ h1 hQ.1) hP.1)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p2
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ w1 w2) (UVRec.nn_add K O _ _ w1 w2)) w3)
      (TripleE.le_of_eq' K O _ _ ?_)
    have s : K.mul (K.mul (cN K 2) (cN K (a + 1))) (K.add (K.add K.one (K.neg (K.mul (K.mul Q Q) (K.mul Q Q)))) (K.neg (K.add (K.mul r r) (K.mul r r))))
        = K.add (K.add (K.mul (cN K 2) (K.mul (cN K (a + 1)) (K.add K.one (K.neg Q))))
            (K.mul (K.mul (K.mul (K.mul (cN K 2) (cN K (a + 1))) Q) (K.add K.one (K.neg Q))) (K.add (K.add K.one Q) (K.mul Q Q))))
          (K.neg (K.mul (K.mul (cN K 2) (cN K (a + 1))) (K.add (K.mul r r) (K.mul r r)))) := by lib_ring
    rw [s, hD, e', e, e2]
    lib_ring
  have dle : O.le (K.mul (cN K (g * g)) (K.add K.one (K.neg (K.mul Q Q)))) K.one := by
    have two := SU2CharExp.pos_of_ge_one K O h1 h10 2 (by decide)
    have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ pD.1 hdp.1) hdp.1
    have e : cN K (a + 1) = K.mul (cN K 2) (cN K (g * g)) := by rw [ha, SU2CharExp.cN_mul]
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ two
    refine O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)
    have s : K.mul (cN K 2) (K.add K.one (K.neg (K.mul (cN K (g * g)) (K.add K.one (K.neg (K.mul Q Q))))))
        = K.add (cN K 2) (K.neg (K.mul (K.mul (cN K 2) (cN K (g * g))) (K.mul (K.add K.one (K.neg Q)) (K.add K.one Q)))) := by lib_ring
    rw [s, ← e, hD, show K.mul (cN K (a + 1)) (K.mul (K.add K.one (K.neg Q)) (K.add K.one Q))
      = K.mul (K.mul (cN K (a + 1)) (K.add K.one (K.neg Q))) (K.add K.one Q) by lib_ring, hD, e2]
    lib_ring
  refine ⟨Q, a, W + 1, ha, by rw [K.mul_comm]; exact hc, hQ, hdp, hs, good, all, ?_⟩
  intro t K' ht0 htne ht hK
  have bd := WilsonFlowBig.tN_bounds K O h1 T t ht0 ht
  have TT : 1 ≤ T * T := Nat.mul_le_mul hT hT
  obtain ⟨i, hi⟩ := ConcHalf.le_ex (8 * (T * T) + 1) K' hK
  refine HeatCut.wl_below K O F h1 h10 t ht0 htne (K.mul Q Q) (K' + 1) (64 * (W + 1) + 61) good (fun m hm => ?_)
  have eK : K' + 1 + 1 = 8 * (T * T) + (i + 2) + 1 := by rw [hi]; lib_nat
  rw [eK]
  refine ratio_le2 K O F h1 h10 t ht0 htne T (T * T) (i + 2) ht TT bd.1 ?_ (K.mul Q Q) hP.1 hP1 (g * g) (4 * g) dle
    (Nat.mul_le_mul (show 1 ≤ 4 by decide) g1) ?_ m (all m hm)
  · refine O.le_trans _ _ _ bd.2 (SU2CharExp.cN_mono K O h1 _ _ ?_)
    have a1 : T ≤ T * T := by
      have z := Nat.mul_le_mul (Nat.le_refl T) hT
      rw [Nat.mul_one] at z
      exact z
    refine Nat.le_trans (Nat.add_le_add a1 a1) ?_
    rw [show 8 * (T * T) + (i + 2) + 2 = T * T + T * T + (6 * (T * T) + i + 4) by lib_nat]
    exact Nat.le_add_right _ _
  · rw [← hgg]
    exact Nat.le_of_eq (by lib_nat)

end LevelSq

#print axioms LevelSq.ratio_le2
#print axioms LevelSq.pick
#print axioms LevelSq.ref_sq
