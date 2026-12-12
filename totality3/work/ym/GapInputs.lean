/-
  ym/GapInputs — T45, G4: the scalar hypotheses of the strong-coupling gap GapZd.gap_Zd at d = 4 hold for a weight
  within ε₀ = 2⁻¹³ of 1 (ChiBound.weight_near_one): with u = 1/2, x = 2⁻⁷, y = 2⁻⁶, κ = 1 + 2⁻¹⁰:
    hxy    x (1 + y)^{32} ≤ y              (Bernoulli: (1+z)^n (1 − n z) ≤ 1)
    hsmall (2ε + ε²)(κ²)^{33} ≤ u x        (ε = 2⁻¹³)
  and the normalisation w ↦ w/(1 + ε₀) gives c₀, m = 1/κ with m ≤ w ≤ 1. Lean 4 core only, no axioms.
-/
import ym.ChiBound

namespace GapInputs

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

abbrev two : R := K.add K.one K.one

/-- **Bernoulli, upper form:** (1 + z)^n (1 − n z) ≤ 1 for z ≥ 0. -/
theorem bern (h1 : O.le K.zero K.one) (z : R) (hz : O.le K.zero z) :
    ∀ n, O.le (K.mul (pwR K (K.add K.one z) n) (K.add K.one (K.neg (K.mul (cN K n) z)))) K.one
  | 0 => by
    show O.le (K.mul K.one (K.add K.one (K.neg (K.mul K.zero z)))) K.one
    have e : K.mul K.one (K.add K.one (K.neg (K.mul K.zero z))) = K.one := by lib_ring
    rw [e]; exact O.le_refl _
  | n + 1 => by
    have ih := bern h1 z hz n
    have P0 : O.le K.zero (pwR K (K.add K.one z) n) := by
      apply AreaLower.pw_nn K O _ _ h1
      have := O.add_le_add _ _ _ _ h1 hz; rw [K.zero_add] at this; exact this
    have N0 : O.le K.zero (K.add K.one (cN K n)) := by
      have := O.add_le_add _ _ _ _ h1 (SU2CharExp.cN_nn K O h1 n); rw [K.zero_add] at this; exact this
    have ee : O.le K.zero (K.mul (pwR K (K.add K.one z) n) (K.mul (K.add K.one (cN K n)) (K.mul z z))) :=
      O.mul_nonneg _ _ P0 (O.mul_nonneg _ _ N0 (O.mul_nonneg _ _ hz hz))
    have np : O.le (K.neg (K.mul (pwR K (K.add K.one z) n) (K.mul (K.add K.one (cN K n)) (K.mul z z)))) K.zero := by
      have := ChiBound.neg_le K O _ _ ee
      have e : K.neg K.zero = K.zero := by
        have := DetChain.add_neg' K K.zero; rw [DetChain.add_zero'] at this; exact this
      rw [e] at this; exact this
    have eq : K.mul (pwR K (K.add K.one z) (n + 1)) (K.add K.one (K.neg (K.mul (cN K (n + 1)) z)))
        = K.add (K.mul (pwR K (K.add K.one z) n) (K.add K.one (K.neg (K.mul (cN K n) z))))
            (K.neg (K.mul (pwR K (K.add K.one z) n) (K.mul (K.add K.one (cN K n)) (K.mul z z)))) := by
      show K.mul (K.mul (pwR K (K.add K.one z) n) (K.add K.one z)) (K.add K.one (K.neg (K.mul (K.add K.one (cN K n)) z))) = _
      lib_ring
    exact O.le_trans _ _ _ (ChiBound.le_of_eq_add K O _ _ _ eq np) ih

theorem cN_pow2 : ∀ k, cN K (2 ^ k) = pwR K (two K) k
  | 0 => SU2CharExp.cN_one K
  | k + 1 => by
    show cN K (2 ^ k * 2) = K.mul (pwR K (two K) k) (two K)
    rw [SU2CharExp.cN_mul, cN_pow2 k]
    show K.mul _ (K.add K.one (K.add K.one K.zero)) = _
    rw [DetChain.add_zero']

/-- 2^k h^k = 1 for h + h = 1 -/
theorem pow2_h (h : R) (hh : K.add h h = K.one) (k : Nat) : K.mul (pwR K (two K) k) (pwR K h k) = K.one := by
  rw [← GKS2.pwR_mul]
  have : K.mul (two K) h = K.one := by
    show K.mul (K.add K.one K.one) h = K.one
    have e : K.mul (K.add K.one K.one) h = K.add h h := by lib_ring
    rw [e, hh]
  rw [this, pw_one']

theorem hle_one (_h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) : O.le h K.one := by
  have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this

theorem one_sub_h (h : R) (hh : K.add h h = K.one) : K.add K.one (K.neg h) = h := by
  rw [← hh]; lib_ring

/-- c·z ≤ h ⇒ h ≤ 1 − c·z -/
theorem h_le_sub (h : R) (hh : K.add h h = K.one) (cz : R) (hc : O.le cz h) : O.le h (K.add K.one (K.neg cz)) := by
  have := O.add_le_add _ _ _ _ (O.le_refl K.one) (ChiBound.neg_le K O _ _ hc)
  rw [one_sub_h K h hh] at this; exact this

/-- **hxy at d = 4:** 2⁻⁷ (1 + 2⁻⁶)^{32} ≤ 2⁻⁶. -/
theorem hxy4 (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) :
    O.le (K.mul (pwR K h 7) (pwR K (K.add K.one (pwR K h 6)) (4 * (2 * 4)))) (pwR K h 6) := by
  have p6 := AreaLower.pw_nn K O h h0 h1 6
  have b : O.le (K.mul (pwR K (K.add K.one (pwR K h 6)) 32) (K.add K.one (K.neg (K.mul (cN K (2 ^ 5)) (pwR K h 6))))) K.one :=
    bern K O h1 (pwR K h 6) p6 32
  have e1 : K.mul (cN K (2 ^ 5)) (pwR K h 6) = h := by
    rw [cN_pow2]
    show K.mul (pwR K (two K) 5) (K.mul (pwR K h 5) h) = h
    rw [← K.mul_assoc, pow2_h K h hh, K.one_mul]
  rw [e1, one_sub_h K h hh] at b
  have := O.mul_le_mul_right _ _ (pwR K h 6) b p6
  rw [K.one_mul] at this
  have e : K.mul (pwR K h 7) (pwR K (K.add K.one (pwR K h 6)) (4 * (2 * 4)))
      = K.mul (K.mul (pwR K (K.add K.one (pwR K h 6)) 32) h) (pwR K h 6) := by
    show K.mul (K.mul (pwR K h 6) h) (pwR K (K.add K.one (pwR K h 6)) 32) = _
    lib_ring
  rw [e]; exact this

/-- κ^66 · h ≤ 1 for κ = 1 + 2⁻¹⁰ -/
theorem k66 (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) :
    O.le (K.mul (pwR K (K.add K.one (pwR K h 10)) 66) h) K.one := by
  have hl := hle_one K O h1 h hh h0
  have p10 := AreaLower.pw_nn K O h h0 h1 10
  have b := bern K O h1 (pwR K h 10) p10 66
  have c1 : O.le (K.mul (cN K 66) (pwR K h 10)) (K.mul (cN K (2 ^ 7)) (pwR K h 10)) :=
    O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 66 (2 ^ 7) (by decide)) p10
  have e1 : K.mul (cN K (2 ^ 7)) (pwR K h 10) = pwR K h 3 := by
    rw [cN_pow2]
    show K.mul (pwR K (two K) 7) (pwR K h (7 + 3)) = pwR K h 3
    rw [GKS.pwR_add, ← K.mul_assoc, pow2_h K h hh, K.one_mul]
  rw [e1] at c1
  have c2 : O.le (pwR K h 3) h := by
    have := ConeBound.pw_anti K O h1 h h0 hl 3 1 (by decide)
    rw [show pwR K h 1 = K.mul K.one h from rfl, K.one_mul] at this; exact this
  have hs := h_le_sub K O h hh _ (O.le_trans _ _ _ c1 c2)
  have P0 : O.le K.zero (pwR K (K.add K.one (pwR K h 10)) 66) := by
    apply AreaLower.pw_nn K O _ _ h1
    have := O.add_le_add _ _ _ _ h1 p10; rw [K.zero_add] at this; exact this
  have m := O.mul_le_mul_right _ _ _ hs P0
  rw [K.mul_comm h, K.mul_comm (K.add K.one _)] at m
  exact O.le_trans _ _ _ m b

/-- **hsmall at d = 4:** (2ε + ε²)(κ²)^{33} ≤ u x for ε = 2⁻¹³, κ = 1 + 2⁻¹⁰, u = 2⁻¹, x = 2⁻⁷. -/
theorem hsmall4 (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) :
    O.le (K.mul (K.add (K.add (pwR K h 13) (pwR K h 13)) (K.mul (pwR K h 13) (pwR K h 13)))
        (pwR K (K.mul (K.add K.one (pwR K h 10)) (K.add K.one (pwR K h 10))) (4 * (2 * 4) + 1)))
      (K.mul h (pwR K h 7)) := by
  have hl := hle_one K O h1 h hh h0
  have pe := AreaLower.pw_nn K O h h0 h1 13
  have e1 : O.le (pwR K h 13) K.one := by
    have := ConeBound.pw_anti K O h1 h h0 hl 13 0 (by decide); exact this
  -- ε² ≤ ε, so 2ε + ε² ≤ 4ε = h¹¹
  have sq : O.le (K.mul (pwR K h 13) (pwR K h 13)) (pwR K h 13) := by
    have := O.mul_le_mul_right _ _ _ e1 pe; rw [K.one_mul] at this; exact this
  have s3 : O.le (K.add (K.add (pwR K h 13) (pwR K h 13)) (K.mul (pwR K h 13) (pwR K h 13)))
      (K.add (K.add (pwR K h 13) (pwR K h 13)) (K.add (pwR K h 13) (pwR K h 13))) := by
    apply O.add_le_add _ _ _ _ (O.le_refl _)
    have := O.add_le_add _ _ _ _ sq pe; rw [DetChain.add_zero'] at this
    exact this
  have e4 : K.add (K.add (pwR K h 13) (pwR K h 13)) (K.add (pwR K h 13) (pwR K h 13)) = pwR K h 11 := by
    show K.add (K.add (K.mul (K.mul (pwR K h 11) h) h) (K.mul (K.mul (pwR K h 11) h) h))
      (K.add (K.mul (K.mul (pwR K h 11) h) h) (K.mul (K.mul (pwR K h 11) h) h)) = pwR K h 11
    have e : K.add (K.add (K.mul (K.mul (pwR K h 11) h) h) (K.mul (K.mul (pwR K h 11) h) h))
        (K.add (K.mul (K.mul (pwR K h 11) h) h) (K.mul (K.mul (pwR K h 11) h) h))
        = K.mul (pwR K h 11) (K.mul (K.add h h) (K.add h h)) := by lib_ring
    rw [e, hh, K.one_mul, K.mul_comm, K.one_mul]
  rw [e4] at s3
  have ek : pwR K (K.mul (K.add K.one (pwR K h 10)) (K.add K.one (pwR K h 10))) (4 * (2 * 4) + 1)
      = pwR K (K.add K.one (pwR K h 10)) 66 := by
    rw [GKS2.pwR_mul, ← GKS.pwR_add]
  rw [ek]
  have P0 : O.le K.zero (pwR K (K.add K.one (pwR K h 10)) 66) := by
    apply AreaLower.pw_nn K O _ _ h1
    have := O.add_le_add _ _ _ _ h1 (AreaLower.pw_nn K O h h0 h1 10); rw [K.zero_add] at this; exact this
  have a := O.mul_le_mul_right _ _ _ s3 P0
  -- h¹¹ κ⁶⁶ = h¹⁰ (κ⁶⁶ h) ≤ h¹⁰ ≤ h⁸ = h · h⁷
  have k := k66 K O h1 h hh h0
  have p10 := AreaLower.pw_nn K O h h0 h1 10
  have b := O.mul_le_mul_right _ _ (pwR K h 10) k p10
  rw [K.one_mul] at b
  have e5 : K.mul (pwR K h 11) (pwR K (K.add K.one (pwR K h 10)) 66)
      = K.mul (K.mul (pwR K (K.add K.one (pwR K h 10)) 66) h) (pwR K h 10) := by
    show K.mul (K.mul (pwR K h 10) h) _ = _; lib_ring
  rw [e5] at a
  have c := ConeBound.pw_anti K O h1 h h0 hl 10 8 (by decide)
  have e6 : K.mul h (pwR K h 7) = pwR K h 8 := by show _ = K.mul (pwR K h 7) h; rw [K.mul_comm]
  rw [e6]
  exact O.le_trans _ _ _ a (O.le_trans _ _ _ b c)

/-- 1 + 2⁻¹³ ≤ (1 + 2⁻¹⁰)(1 − 2⁻¹³) -/
theorem kappa_ineq (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) :
    O.le (K.add K.one (pwR K h 13)) (K.mul (K.add K.one (pwR K h 10)) (K.add K.one (K.neg (pwR K h 13)))) := by
  have hl := hle_one K O h1 h hh h0
  have e2 : K.add (pwR K h 13) (pwR K h 13) = pwR K h 12 := by
    show K.add (K.mul (pwR K h 12) h) (K.mul (pwR K h 12) h) = pwR K h 12
    have d : K.add (K.mul (pwR K h 12) h) (K.mul (pwR K h 12) h) = K.mul (pwR K h 12) (K.add h h) := by lib_ring
    rw [d, hh, K.mul_comm, K.one_mul]
  have e23 : K.mul (pwR K h 10) (pwR K h 13) = pwR K h 23 := (GKS.pwR_add K h 10 13).symm
  have e11 : K.add (pwR K h 12) (pwR K h 12) = pwR K h 11 := by
    show K.add (K.mul (pwR K h 11) h) (K.mul (pwR K h 11) h) = pwR K h 11
    have d : K.add (K.mul (pwR K h 11) h) (K.mul (pwR K h 11) h) = K.mul (pwR K h 11) (K.add h h) := by lib_ring
    rw [d, hh, K.mul_comm, K.one_mul]
  have X : O.le (K.add (pwR K h 12) (pwR K h 23)) (pwR K h 10) := by
    have a := O.add_le_add _ _ _ _ (O.le_refl (pwR K h 12)) (ConeBound.pw_anti K O h1 h h0 hl 23 12 (by decide))
    rw [e11] at a
    exact O.le_trans _ _ _ a (ConeBound.pw_anti K O h1 h h0 hl 11 10 (by decide))
  have br := ChiBound.sub_nonpos K O _ _ X
  have br0 : O.le K.zero (K.add (pwR K h 10) (K.neg (K.add (pwR K h 12) (pwR K h 23)))) := by
    have := ChiBound.neg_le K O _ _ br
    have e : K.neg K.zero = K.zero := by
      have := DetChain.add_neg' K K.zero; rw [DetChain.add_zero'] at this; exact this
    rw [e] at this
    have e' : K.neg (K.add (K.add (pwR K h 12) (pwR K h 23)) (K.neg (pwR K h 10)))
        = K.add (pwR K h 10) (K.neg (K.add (pwR K h 12) (pwR K h 23))) := by lib_ring
    rw [e'] at this; exact this
  have eq : K.mul (K.add K.one (pwR K h 10)) (K.add K.one (K.neg (pwR K h 13)))
      = K.add (K.add K.one (pwR K h 13)) (K.add (pwR K h 10)
          (K.neg (K.add (K.add (pwR K h 13) (pwR K h 13)) (K.mul (pwR K h 10) (pwR K h 13))))) := by lib_ring
  rw [eq, e2, e23]
  have := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (pwR K h 13))) br0
  rw [DetChain.add_zero'] at this; exact this

section Norm
variable (F : OField.OF K O)

/-- **Normalisation:** for a weight 1 + v with |v| ≤ ε = 2⁻¹³, s = 1/(1 + ε), κ = 1 + 2⁻¹⁰, m = 1/κ give every
  scalar hypothesis of GapZd.gap_Zd on (c₀, f) = (s, s v). -/
theorem norm_ok (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) :
    let e := pwR K h 13
    let s := F.inv (K.add K.one e)
    let κ := K.add K.one (pwR K h 10)
    let m := F.inv κ
    (O.le K.zero s ∧ O.le s K.one) ∧ (O.le K.zero m ∧ O.le m K.one) ∧ O.le K.one κ ∧ K.mul κ m = K.one ∧
    ∀ v, O.le (K.neg e) v → O.le v e →
      (O.le m (K.add s (K.mul s v)) ∧ O.le (K.add s (K.mul s v)) K.one) ∧
      (O.le (K.neg e) (K.mul s v) ∧ O.le (K.mul s v) e) := by
  intro e s κ m
  have pe : O.le K.zero e := AreaLower.pw_nn K O h h0 h1 13
  have ge1 : ∀ a : R, O.le K.zero a → O.le K.one (K.add K.one a) := fun a ha => by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) ha; rw [DetChain.add_zero'] at this; exact this
  have ne0 : ∀ a : R, O.le K.one a → a ≠ K.zero := fun a ha hz => by
    rw [hz] at ha; exact h10 (O.le_antisymm _ _ ha h1)
  have nn : ∀ a : R, O.le K.one a → O.le K.zero a := fun a ha => O.le_trans _ _ _ h1 ha
  -- inverse of something ≥ 1 lies in [0, 1]
  have invb : ∀ a : R, O.le K.one a → O.le K.zero (F.inv a) ∧ O.le (F.inv a) K.one := fun a ha => by
    have p := F.inv_pos a (nn a ha) (ne0 a ha)
    refine ⟨p, ?_⟩
    have := O.mul_le_mul_right _ _ _ ha p
    rw [K.one_mul, F.mul_inv a (ne0 a ha)] at this; exact this
  have E1 := ge1 e pe
  have K1 : O.le K.one κ := ge1 _ (AreaLower.pw_nn K O h h0 h1 10)
  have sb := invb _ E1
  have mb := invb _ K1
  have km : K.mul κ m = K.one := F.mul_inv κ (ne0 κ K1)
  have se : K.mul (K.add K.one e) s = K.one := F.mul_inv _ (ne0 _ E1)
  refine ⟨sb, mb, K1, km, ?_⟩
  intro v hv1 hv2
  have hsv : K.add s (K.mul s v) = K.mul s (K.add K.one v) := by lib_ring
  -- m ≤ s (1 − e)
  have ms : O.le m (K.mul s (K.add K.one (K.neg e))) := by
    have c0 : O.le K.zero (K.mul κ (K.add K.one e)) := O.mul_nonneg _ _ (nn κ K1) (nn _ E1)
    have c1 : O.le K.one (K.mul κ (K.add K.one e)) := by
      have := O.mul_le_mul_right _ _ _ K1 (nn _ E1); rw [K.one_mul] at this; exact O.le_trans _ _ _ E1 this
    apply O.pos_cancel _ _ _ c0 (ne0 _ c1)
    have l : K.mul m (K.mul κ (K.add K.one e)) = K.add K.one e := by
      rw [← K.mul_assoc, K.mul_comm m, km, K.one_mul]
    have r : K.mul (K.mul s (K.add K.one (K.neg e))) (K.mul κ (K.add K.one e)) = K.mul κ (K.add K.one (K.neg e)) := by
      have : K.mul (K.mul s (K.add K.one (K.neg e))) (K.mul κ (K.add K.one e))
          = K.mul (K.mul (K.add K.one e) s) (K.mul κ (K.add K.one (K.neg e))) := by lib_ring
      rw [this, se, K.one_mul]
    rw [l, r]; exact kappa_ineq K O h1 h hh h0
  -- 1 − e ≤ 1 + v ≤ 1 + e
  have lo : O.le (K.add K.one (K.neg e)) (K.add K.one v) := O.add_le_add _ _ _ _ (O.le_refl _) hv1
  have hi : O.le (K.add K.one v) (K.add K.one e) := O.add_le_add _ _ _ _ (O.le_refl _) hv2
  have slo := O.mul_le_mul_right _ _ _ lo sb.1
  have shi := O.mul_le_mul_right _ _ _ hi sb.1
  rw [K.mul_comm _ s, K.mul_comm _ s] at slo shi
  rw [K.mul_comm _ s] at se
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hsv]; exact O.le_trans _ _ _ ms slo
  · rw [hsv]; rw [se] at shi; exact shi
  · -- −e ≤ −(s e) ≤ s v
    have a := O.mul_le_mul_right _ _ _ hv1 sb.1
    rw [DetChain.neg_mul_left, K.mul_comm e, K.mul_comm v] at a
    have b := O.mul_le_mul_right _ _ _ sb.2 pe
    rw [K.one_mul] at b
    exact O.le_trans _ _ _ (ChiBound.neg_le K O _ _ b) a
  · have a := O.mul_le_mul_right _ _ _ hv2 sb.1
    rw [K.mul_comm v, K.mul_comm e] at a
    have b := O.mul_le_mul_right _ _ _ sb.2 pe
    rw [K.one_mul] at b
    exact O.le_trans _ _ _ a b

end Norm

end GapInputs

#print axioms GapInputs.bern
#print axioms GapInputs.pow2_h
#print axioms GapInputs.hxy4
#print axioms GapInputs.k66
#print axioms GapInputs.hsmall4
#print axioms GapInputs.kappa_ineq
#print axioms GapInputs.norm_ok
