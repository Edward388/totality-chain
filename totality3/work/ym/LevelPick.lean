/-
  ym/LevelPick — T45, MK-start: the choice of the slope and of the level of the reference for the Wilson list.
  With g = 4T(4T+1) and D = 2g² the base is P = 1 − 1/D, and the level is the first one at which the last ratio of the cut heat list
  is at most 1/(2g).  The test is an inequality between natural numbers, so the first level is found without any choice:
    bern_nat   a^k (a+k) ≤ a (a+1)^k
    low_nat    (a+1)^k (a+1) ≤ a^k (a+1) + k (a+1)^k
    pick       a first V with 2g a^(128V+127) ≤ (a+1)^(128V+127); it is not 0 and 128V + 127 ≥ g²
    ref_ex     **for every T ≥ 1 and t ≤ T: a base P < 1 and a level S = 64(V+1), as large as g², such that the cut heat list of base P
               with S terms is v-good and the cut Wilson list (β = 2t) lies below it in ratio order**, for every truncation from 8T² + 1 on
  Lean 4 core only, no axioms.
-/
import ym.HeatCut
import ym.WilsonFlowBig
import ym.ConcHalf
import ym.FlowAll

namespace LevelPick

open YMChain LinkIntegral SU2Char HeatPair MonoRef

theorem bern_nat (a : Nat) : ∀ k, a ^ k * (a + k) ≤ a * (a + 1) ^ k
  | 0 => by
    show 1 * (a + 0) ≤ a * 1
    rw [Nat.one_mul, Nat.mul_one]
    exact Nat.le_refl _
  | k + 1 => by
    have ih := Nat.mul_le_mul (bern_nat a k) (Nat.le_refl (a + 1))
    show a ^ k * a * (a + (k + 1)) ≤ a * ((a + 1) ^ k * (a + 1))
    generalize a ^ k = x at ih ⊢
    generalize (a + 1) ^ k = y at ih ⊢
    rw [show a * (y * (a + 1)) = a * y * (a + 1) by lib_nat]
    refine Nat.le_trans ?_ ih
    rw [show x * (a + k) * (a + 1) = x * a * (a + (k + 1)) + x * k by lib_nat]
    exact Nat.le_add_right _ _

theorem low_nat (a : Nat) : ∀ k, (a + 1) ^ k * (a + 1) ≤ a ^ k * (a + 1) + k * (a + 1) ^ k
  | 0 => Nat.le_add_right _ _
  | k + 1 => by
    have ih := Nat.mul_le_mul (low_nat a k) (Nat.le_refl a)
    show (a + 1) ^ k * (a + 1) * (a + 1) ≤ a ^ k * a * (a + 1) + (k + 1) * ((a + 1) ^ k * (a + 1))
    generalize a ^ k = y at ih ⊢
    generalize (a + 1) ^ k = x at ih ⊢
    rw [show x * (a + 1) * (a + 1) = x * (a + 1) * a + x * (a + 1) by lib_nat]
    refine Nat.le_trans (Nat.add_le_add_right ih (x * (a + 1))) ?_
    rw [show y * a * (a + 1) + (k + 1) * (x * (a + 1)) = (y * (a + 1) + k * x) * a + x * (a + 1) + k * x by lib_nat]
    exact Nat.le_add_right _ _

/-- the test -/
def Low (g a V : Nat) : Prop := 2 * g * a ^ (128 * V + 127) ≤ (a + 1) ^ (128 * V + 127)

theorem search (g a : Nat) : ∀ n, Low g a n → ∃ V, Low g a V ∧ (V = 0 ∨ ∃ W, V = W + 1 ∧
    (a + 1) ^ (128 * W + 127) ≤ 2 * g * a ^ (128 * W + 127))
  | 0, h => ⟨0, h, Or.inl rfl⟩
  | n + 1, h => by
    cases Nat.lt_or_ge ((a + 1) ^ (128 * n + 127)) (2 * g * a ^ (128 * n + 127)) with
    | inl l => exact ⟨n + 1, h, Or.inr ⟨n, rfl, Nat.le_of_lt l⟩⟩
    | inr l => exact search g a n l

theorem pos_mul_le (c x y : Nat) (hc : 1 ≤ c) (h : c * x ≤ c * y) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inr g => exact g
  | inl g =>
    have a := Nat.mul_le_mul (Nat.le_refl c) g
    have b : c * y + c ≤ c * y := by
      have e : c * (y + 1) = c * y + c := by lib_nat
      rw [← e]
      exact Nat.le_trans a h
    exact absurd (Nat.le_trans (Nat.add_le_add_left hc (c * y)) b) (Nat.not_succ_le_self _)

theorem one_pw (b : Nat) (hb : 1 ≤ b) : ∀ n, 1 ≤ b ^ n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.mul_le_mul (one_pw b hb n) hb

theorem pos_add_le (c x y : Nat) (h : c + x ≤ c + y) : x ≤ y := by
  induction c with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ c ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

/-- **the first level** -/
theorem pick (g a : Nat) (hg : 20 ≤ g) (ha : a + 1 = 2 * (g * g)) : ∃ W, Low g a (W + 1) ∧
    (a + 1) ^ (128 * W + 127) ≤ 2 * g * a ^ (128 * W + 127) ∧ g * g ≤ 128 * (W + 1) + 127 := by
  have g1 : 1 ≤ g := Nat.le_trans (by decide) hg
  have gg : 1 ≤ g * g := Nat.mul_le_mul g1 g1
  have a1 : 1 ≤ a := by
    have h : 2 ≤ a + 1 := by rw [ha]; exact Nat.mul_le_mul (Nat.le_refl 2) gg
    exact Nat.le_of_succ_le_succ h
  have ex : Low g a (2 * g * a) := by
    apply pos_mul_le a _ _ a1
    have b := bern_nat a (128 * (2 * g * a) + 127)
    refine Nat.le_trans ?_ b
    have k : 2 * g * a ≤ a + (128 * (2 * g * a) + 127) := by
      rw [show a + (128 * (2 * g * a) + 127) = 2 * g * a + (a + 127 * (2 * g * a) + 127) by lib_nat]
      exact Nat.le_add_right _ _
    have m := Nat.mul_le_mul (Nat.le_refl (a ^ (128 * (2 * g * a) + 127))) k
    generalize a ^ (128 * (2 * g * a) + 127) = x at m ⊢
    rw [show a * (2 * g * x) = x * (2 * g * a) by lib_nat]
    exact m
  have low : ∀ V, Low g a V → g * g ≤ 128 * V + 127 := fun V h => by
    have l := low_nat a (128 * V + 127)
    have h' : 2 * g * a ^ (128 * V + 127) ≤ (a + 1) ^ (128 * V + 127) := h
    have xp := one_pw (a + 1) (Nat.succ_le_succ (Nat.zero_le a)) (128 * V + 127)
    generalize (a + 1) ^ (128 * V + 127) = x at l h' xp
    generalize a ^ (128 * V + 127) = y at l h'
    have s1 := Nat.mul_le_mul (Nat.le_refl (2 * g)) l
    have s2 := Nat.mul_le_mul h' (Nat.le_refl (a + 1))
    have s3 : x * (2 * g * (a + 1)) ≤ x * ((a + 1) + 2 * g * (128 * V + 127)) := by
      rw [show x * (2 * g * (a + 1)) = 2 * g * (x * (a + 1)) by lib_nat]
      refine Nat.le_trans s1 ?_
      rw [show 2 * g * (y * (a + 1) + (128 * V + 127) * x) = 2 * g * y * (a + 1) + 2 * g * (128 * V + 127) * x by lib_nat,
        show x * (a + 1 + 2 * g * (128 * V + 127)) = x * (a + 1) + 2 * g * (128 * V + 127) * x by lib_nat]
      exact Nat.add_le_add_right s2 _
    have s4 := pos_mul_le x _ _ xp s3
    rw [ha] at s4
    apply pos_mul_le (2 * g) _ _ (Nat.mul_le_mul (show 1 ≤ 2 by decide) g1)
    have s5 : 2 * (g * g) + 2 * g * (g * g) ≤ 2 * (g * g) + 2 * g * (128 * V + 127) := by
      refine Nat.le_trans ?_ s4
      have e : 2 * g * (2 * (g * g)) = 2 * g * (g * g) + g * (2 * (g * g)) := by lib_nat
      rw [e, Nat.add_comm]
      have f := Nat.mul_le_mul g1 (Nat.le_refl (2 * (g * g)))
      rw [Nat.one_mul] at f
      exact Nat.add_le_add_left f _
    exact pos_add_le _ _ _ s5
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

theorem pw_tr (P : R) (a : Nat) (h : K.mul (cN K (a + 1)) P = cN K a) : ∀ k,
    K.mul (cN K ((a + 1) ^ k)) (pwR K P k) = cN K (a ^ k)
  | 0 => by
    show K.mul (cN K 1) K.one = cN K 1
    lib_ring
  | k + 1 => by
    have ih := pw_tr P a h k
    show K.mul (cN K ((a + 1) ^ k * (a + 1))) (K.mul (pwR K P k) P) = cN K (a ^ k * a)
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul K (a ^ k), ← ih, ← h]
    generalize cN K ((a + 1) ^ k) = x
    generalize cN K (a + 1) = y
    generalize pwR K P k = z
    lib_ring

/-- **the reference of the Wilson list** -/
theorem ref_ex (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (T : Nat) (hT : 1 ≤ T) : ∃ P V, YMChain.Pos K O P ∧
    YMChain.Pos K O (K.add K.one (K.neg P)) ∧ K.mul (cN K (2 * ((4 * T * (4 * T + 1)) * (4 * T * (4 * T + 1))))) (K.add K.one (K.neg P)) = K.one ∧
    (4 * T * (4 * T + 1)) * (4 * T * (4 * T + 1)) ≤ 128 * V + 127 ∧
    L1Full.Good K O (refL K (HeatCut.r0 K P) (fun _ => K.mul P P) (64 * V + 61)) ∧
    (∀ m, m < 64 * V + 61 + 2 → O.le K.one (K.mul (cN K (4 * (4 * T * (4 * T + 1)))) (pwR K P (m + m + 3)))) ∧
    ∀ (t : R) (K' : Nat), O.le K.zero t → t ≠ K.zero → O.le t (cN K T) → 8 * (T * T) + 1 ≤ K' →
      FlowCmp.Below K O (WilsonCone.wl K O F t (K' + 1) (64 * V + 61 + 3)) (refL K (HeatCut.r0 K P) (fun _ => K.mul P P) (64 * V + 61)) := by
  have hg : 20 ≤ 4 * T * (4 * T + 1) := by
    have a := Nat.mul_le_mul (Nat.le_refl 4) hT
    exact Nat.mul_le_mul a (Nat.succ_le_succ a)
  generalize hgg : 4 * T * (4 * T + 1) = g at hg ⊢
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
  have hP : YMChain.Pos K O (K.mul (cN K a) (F.inv (cN K (a + 1)))) := B2Box.pos_mul K O _ _ pa pi
  have hd : K.add K.one (K.neg (K.mul (cN K a) (F.inv (cN K (a + 1))))) = F.inv (cN K (a + 1)) := by
    rw [cN_add, SU2CharExp.cN_one] at ei ⊢
    generalize F.inv (K.add (cN K a) K.one) = i at ei ⊢
    generalize cN K a = x at ei ⊢
    rw [← ei]
    lib_ring
  have hc : K.mul (cN K (a + 1)) (K.mul (cN K a) (F.inv (cN K (a + 1)))) = cN K a := by
    rw [show K.mul (cN K (a + 1)) (K.mul (cN K a) (F.inv (cN K (a + 1)))) = K.mul (cN K a) (K.mul (cN K (a + 1)) (F.inv (cN K (a + 1)))) by lib_ring, ei]
    lib_ring
  generalize K.mul (cN K a) (F.inv (cN K (a + 1))) = P at hP hd hc
  have hdp : YMChain.Pos K O (K.add K.one (K.neg P)) := by rw [hd]; exact pi
  have hP1 : O.le P K.one := VThetaLo.le_of_sub_nn K O _ _ hdp.1
  have hD : K.mul (cN K (a + 1)) (K.add K.one (K.neg P)) = K.one := by rw [hd]; exact ei
  have tr := pw_tr K P a hc
  have pwp : ∀ k, YMChain.Pos K O (cN K ((a + 1) ^ k)) := fun k =>
    SU2CharExp.pos_of_ge_one K O h1 h10 _ (one_pw (a + 1) (Nat.succ_le_succ (Nat.zero_le a)) k)
  have rlast : O.le (K.mul (cN K (2 * g)) (pwR K P (128 * (W + 1) + 127))) K.one := by
    have h := SU2CharExp.cN_mono K O h1 _ _ hV
    rw [SU2CharExp.cN_mul K (2 * g), ← tr] at h
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ (pwp (128 * (W + 1) + 127))
    exact O.le_trans _ _ _ (UVRec.to_sub K O _ _ h) (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have rprev : O.le K.one (K.mul (cN K (2 * g)) (pwR K P (128 * W + 127))) := by
    have h := SU2CharExp.cN_mono K O h1 _ _ hW
    rw [SU2CharExp.cN_mul K (2 * g), ← tr] at h
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ (pwp (128 * W + 127))
    exact O.le_trans _ _ _ (UVRec.to_sub K O _ _ h) (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have half : O.le K.one (K.mul (cN K 2) (pwR K P 128)) := by
    have b := Bern.bern_lo K O h1 P hP.1 hP1 128
    have c : 2 * 128 ≤ a + 1 := by
      rw [ha]
      exact Nat.le_trans (by decide) (Nat.mul_le_mul (Nat.le_refl 2) gg)
    have c' := SU2CharExp.cN_mono K O h1 _ _ c
    rw [SU2CharExp.cN_mul] at c'
    have w1 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (UVRec.to_sub K O _ _ b)
    have w2 := O.mul_nonneg _ _ hdp.1 (UVRec.to_sub K O _ _ c')
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ w1 w2) ?_
    have e2 : cN K 2 = K.add K.one K.one := by
      show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
      lib_ring
    rw [e2]
    generalize K.add K.one (K.neg P) = δ at hD ⊢
    generalize cN K (a + 1) = d at hD ⊢
    generalize cN K 128 = n
    generalize pwR K P 128 = x
    rw [show K.mul δ (K.add d (K.neg (K.mul (K.add K.one K.one) n))) = K.add (K.mul d δ) (K.neg (K.mul δ (K.mul (K.add K.one K.one) n))) by lib_ring, hD]
    lib_ring
  have all : ∀ m, m < 64 * (W + 1) + 61 + 2 → O.le K.one (K.mul (cN K (4 * g)) (pwR K P (m + m + 3))) := fun m hm => by
    have le : m + m + 3 ≤ 128 * W + 127 + 128 := by
      have h := Nat.le_of_lt_succ hm
      have h2 := Nat.add_le_add_right (Nat.add_le_add h h) 3
      rw [show 64 * (W + 1) + 61 + 1 + (64 * (W + 1) + 61 + 1) + 3 = 128 * W + 127 + 128 by lib_nat] at h2
      exact h2
    obtain ⟨c, hc'⟩ := ConcHalf.le_ex _ _ le
    have an := FlowAll.pw_anti K O h1 P hP.1 hP1 (m + m + 3) c
    rw [← hc', GKS.pwR_add] at an
    have gn := B2Box.cN_nn K O h1 (4 * g)
    have w1 := O.mul_nonneg _ _ gn (UVRec.to_sub K O _ _ an)
    have w2 := UVRec.to_sub K O _ _ rprev
    have w3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (2 * g)) (AreaLower.pw_nn K O P hP.1 h1 (128 * W + 127))) (UVRec.to_sub K O _ _ half)
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ w1 w2) w3) ?_
    rw [show 4 * g = 2 * g * 2 by lib_nat, SU2CharExp.cN_mul K (2 * g) 2]
    generalize pwR K P (m + m + 3) = x
    generalize pwR K P (128 * W + 127) = y
    generalize pwR K P 128 = z
    generalize cN K (2 * g) = c
    generalize cN K 2 = d
    lib_ring
  have good : L1Full.Good K O (refL K (HeatCut.r0 K P) (fun _ => K.mul P P) (64 * (W + 1) + 61)) := by
    refine HeatCut.cut_good K O F h1 h10 P hP hP1 (64 * (W + 1) + 60) ?_
    rw [show 64 * (W + 1) + 60 + 2 + (64 * (W + 1) + 60 + 2) + 3 = 128 * (W + 1) + 127 by lib_nat]
    have rn := AreaLower.pw_nn K O P hP.1 h1 (128 * (W + 1) + 127)
    generalize pwR K P (128 * (W + 1) + 127) = r at rlast rn
    have gn := B2Box.cN_nn K O h1 (2 * g)
    have p2 : YMChain.Pos K O (K.mul (cN K 2) (cN K (a + 1))) := B2Box.pos_mul K O _ _ (SU2CharExp.pos_of_ge_one K O h1 h10 2 (by decide)) pD
    have e : cN K (a + 1) = K.mul (cN K 2) (K.mul (cN K g) (cN K g)) := by rw [ha, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
    have e' : cN K (2 * g) = K.mul (cN K 2) (cN K g) := SU2CharExp.cN_mul K 2 g
    have w1 := UVRec.to_sub K O _ _ rlast
    have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ gn rn) w1
    have w3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ p2.1 hP.1) hdp.1
    have e2 : cN K 2 = K.add K.one K.one := by
      show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
      lib_ring
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p2
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ w1 w2) (UVRec.nn_add K O _ _ w1 w2)) w3) (O.le_refl _))
      (TripleE.le_of_eq' K O _ _ ?_)
    have s : K.mul (K.mul (cN K 2) (cN K (a + 1))) (K.add (K.add K.one (K.neg (K.mul P P))) (K.neg (K.add (K.mul r r) (K.mul r r))))
        = K.add (K.add (K.mul (cN K 2) (K.mul (cN K (a + 1)) (K.add K.one (K.neg P))))
            (K.mul (K.mul (K.mul (cN K 2) (cN K (a + 1))) P) (K.add K.one (K.neg P))))
          (K.neg (K.mul (K.mul (cN K 2) (cN K (a + 1))) (K.add (K.mul r r) (K.mul r r)))) := by lib_ring
    rw [s, hD, e', e, e2]
    lib_ring
  refine ⟨P, W + 1, hP, hdp, by rw [← ha]; exact hD, hs, good, all, ?_⟩
  intro t K' ht0 htne ht hK
  have bd := WilsonFlowBig.tN_bounds K O h1 T t ht0 ht
  have TT : 1 ≤ T * T := Nat.mul_le_mul hT hT
  obtain ⟨i, hi⟩ := ConcHalf.le_ex (8 * (T * T) + 1) K' hK
  refine HeatCut.wl_below K O F h1 h10 t ht0 htne P (K' + 1) (64 * (W + 1) + 61) good (fun m hm => ?_)
  have eK : K' + 1 + 1 = 8 * (T * T) + (i + 2) + 1 := by rw [hi]; lib_nat
  rw [eK]
  refine HeatCut.ratio_le K O F h1 h10 t ht0 htne T (T * T) (i + 2) ht TT bd.1 ?_ P hP.1 hP1 (a + 1) (4 * g) hD
    (Nat.mul_le_mul (show 1 ≤ 4 by decide) g1) ?_ m (all m hm)
  · refine O.le_trans _ _ _ bd.2 (SU2CharExp.cN_mono K O h1 _ _ ?_)
    have a1 : T ≤ T * T := by
      have z := Nat.mul_le_mul (Nat.le_refl T) hT
      rw [Nat.mul_one] at z
      exact z
    refine Nat.le_trans (Nat.add_le_add a1 a1) ?_
    rw [show 8 * (T * T) + (i + 2) + 2 = T * T + T * T + (6 * (T * T) + i + 4) by lib_nat]
    exact Nat.le_add_right _ _
  · rw [ha, ← hgg]
    exact Nat.le_of_eq (by lib_nat)

end LevelPick

#print axioms LevelPick.bern_nat
#print axioms LevelPick.low_nat
#print axioms LevelPick.pick
#print axioms LevelPick.ref_ex
