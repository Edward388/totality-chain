/-
  ym/GapInputsK — T45, G9: the scalar hypotheses of GapZd.gap_Zd in every dimension d, with constants depending on
  k where 8d ≤ 2^k and 16d + 2 ≤ 2^{k+2}: ε = 2^{-(k+7)}, κ = 1 + 2^{-(k+4)}, u = 1/2, x = 2^{-(k+2)}, y = 2^{-(k+1)}.
    hxyK     x (1 + y)^{8d} ≤ y                (Bernoulli with n = 2^k)
    hsmallK  (2ε + ε²)(κ²)^{8d+1} ≤ u x         (Bernoulli with n = 2^{k+2})
    normK    w ↦ w/(1 + ε) gives c₀, m = 1/κ with m ≤ w ≤ 1 for |w − 1| ≤ ε
  Lean 4 core only, no axioms.
-/
import ym.GapInputs
import ym.GapConeD

namespace GapInputsK

open YMChain LinkIntegral SU2Char GapInputs

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_succ (h : R) (n : Nat) : pwR K h (n + 1) = K.mul (pwR K h n) h := rfl

/-- 2^k · h^{k+j} = h^j -/
theorem pow2_hk (h : R) (hh : K.add h h = K.one) (k j : Nat) : K.mul (cN K (2 ^ k)) (pwR K h (k + j)) = pwR K h j := by
  rw [cN_pow2, GKS.pwR_add, ← K.mul_assoc, pow2_h K h hh k, K.one_mul]

/-- p + p = h^{n} when p = h^{n+1} -/
theorem dbl (h : R) (hh : K.add h h = K.one) (n : Nat) : K.add (pwR K h (n + 1)) (pwR K h (n + 1)) = pwR K h n := by
  show K.add (K.mul (pwR K h n) h) (K.mul (pwR K h n) h) = pwR K h n
  have d : K.add (K.mul (pwR K h n) h) (K.mul (pwR K h n) h) = K.mul (pwR K h n) (K.add h h) := by lib_ring
  rw [d, hh, K.mul_comm, K.one_mul]

theorem hxyK (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (d k : Nat)
    (hd : 4 * (2 * d) ≤ 2 ^ k) :
    O.le (K.mul (pwR K h (k + 2)) (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d)))) (pwR K h (k + 1)) := by
  have py := AreaLower.pw_nn K O h h0 h1 (k + 1)
  have y1 : O.le K.one (K.add K.one (pwR K h (k + 1))) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) py; rw [DetChain.add_zero'] at this; exact this
  have b := bern K O h1 (pwR K h (k + 1)) py (2 ^ k)
  rw [pow2_hk K h hh k 1, show pwR K h 1 = h from by show K.mul K.one h = h; rw [K.one_mul], one_sub_h K h hh] at b
  have m := GapConeD.le_pow K O h1 _ y1 _ _ hd
  have P0 := AreaLower.pw_nn K O _ (O.le_trans _ _ _ h1 y1) h1 (4 * (2 * d))
  -- x (1+y)^{8d} = h^{k+1} · ((1+y)^{8d} h) ≤ h^{k+1} · ((1+y)^{2^k} h) ≤ h^{k+1}
  have a := O.mul_le_mul_right _ _ h m h0
  have c := O.le_trans _ _ _ a b
  have := O.mul_le_mul_right _ _ (pwR K h (k + 1)) c py
  rw [K.one_mul] at this
  have e : K.mul (pwR K h (k + 2)) (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d)))
      = K.mul (K.mul (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d))) h) (pwR K h (k + 1)) := by
    show K.mul (K.mul (pwR K h (k + 1)) h) _ = _; lib_ring
  rw [e]; exact this

/-- κ^{2^{k+2}} · h ≤ 1 for κ = 1 + h^{k+4} -/
theorem kpow (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (k : Nat) :
    O.le (K.mul (pwR K (K.add K.one (pwR K h (k + 4))) (2 ^ (k + 2))) h) K.one := by
  have hl := hle_one K O h1 h hh h0
  have pz := AreaLower.pw_nn K O h h0 h1 (k + 4)
  have b := bern K O h1 (pwR K h (k + 4)) pz (2 ^ (k + 2))
  have e : K.mul (cN K (2 ^ (k + 2))) (pwR K h (k + 4)) = pwR K h 2 := by
    rw [show k + 4 = (k + 2) + 2 from by lib_nat]; exact pow2_hk K h hh (k + 2) 2
  rw [e] at b
  have c2 : O.le (pwR K h 2) h := by
    have := ConeBound.pw_anti K O h1 h h0 hl 2 1 (by decide)
    rw [show pwR K h 1 = h from by show K.mul K.one h = h; rw [K.one_mul]] at this; exact this
  have hs := h_le_sub K O h hh _ c2
  have P0 : O.le K.zero (pwR K (K.add K.one (pwR K h (k + 4))) (2 ^ (k + 2))) := by
    apply AreaLower.pw_nn K O _ _ h1
    have := O.add_le_add _ _ _ _ h1 pz; rw [K.zero_add] at this; exact this
  have m := O.mul_le_mul_right _ _ _ hs P0
  rw [K.mul_comm h, K.mul_comm (K.add K.one _)] at m
  exact O.le_trans _ _ _ m b

theorem hsmallK (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (d k : Nat)
    (hd : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + 2)) :
    O.le (K.mul (K.add (K.add (pwR K h (k + 7)) (pwR K h (k + 7))) (K.mul (pwR K h (k + 7)) (pwR K h (k + 7))))
        (pwR K (K.mul (K.add K.one (pwR K h (k + 4))) (K.add K.one (pwR K h (k + 4)))) (4 * (2 * d) + 1)))
      (K.mul h (pwR K h (k + 2))) := by
  have hl := hle_one K O h1 h hh h0
  have pe := AreaLower.pw_nn K O h h0 h1 (k + 7)
  have pz := AreaLower.pw_nn K O h h0 h1 (k + 4)
  have k1 : O.le K.one (K.add K.one (pwR K h (k + 4))) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) pz; rw [DetChain.add_zero'] at this; exact this
  have e1 : O.le (pwR K h (k + 7)) K.one := ConeBound.pw_anti K O h1 h h0 hl (k + 7) 0 (Nat.zero_le _)
  have sq : O.le (K.mul (pwR K h (k + 7)) (pwR K h (k + 7))) (pwR K h (k + 7)) := by
    have := O.mul_le_mul_right _ _ _ e1 pe; rw [K.one_mul] at this; exact this
  have pp : O.le (pwR K h (k + 7)) (K.add (pwR K h (k + 7)) (pwR K h (k + 7))) := by
    have := O.add_le_add _ _ _ _ (O.le_refl (pwR K h (k + 7))) pe; rw [DetChain.add_zero'] at this; exact this
  have d6 : K.add (pwR K h (k + 7)) (pwR K h (k + 7)) = pwR K h (k + 6) := dbl K h hh (k + 6)
  have d5 : K.add (pwR K h (k + 6)) (pwR K h (k + 6)) = pwR K h (k + 5) := dbl K h hh (k + 5)
  have s3 : O.le (K.add (K.add (pwR K h (k + 7)) (pwR K h (k + 7))) (K.mul (pwR K h (k + 7)) (pwR K h (k + 7))))
      (pwR K h (k + 5)) := by
    have a := O.add_le_add _ _ _ _ (O.le_refl (K.add (pwR K h (k + 7)) (pwR K h (k + 7)))) (O.le_trans _ _ _ sq pp)
    rw [d6, d5] at a
    rw [d6]; exact a
  -- (κ²)^{8d+1} = κ^{2(8d+1)} ≤ κ^{2^{k+2}}
  have ek : pwR K (K.mul (K.add K.one (pwR K h (k + 4))) (K.add K.one (pwR K h (k + 4)))) (4 * (2 * d) + 1)
      = pwR K (K.add K.one (pwR K h (k + 4))) (2 * (4 * (2 * d) + 1)) := by
    rw [GKS2.pwR_mul, ← GKS.pwR_add, show (4 * (2 * d) + 1) + (4 * (2 * d) + 1) = 2 * (4 * (2 * d) + 1) from by lib_nat]
  rw [ek]
  have m := GapConeD.le_pow K O h1 _ k1 _ _ hd
  have P0 : O.le K.zero (pwR K (K.add K.one (pwR K h (k + 4))) (2 * (4 * (2 * d) + 1))) :=
    AreaLower.pw_nn K O _ (O.le_trans _ _ _ h1 k1) h1 _
  have a := O.mul_le_mul_right _ _ _ s3 P0
  -- h^{k+5} κ^N = h^{k+4} (κ^N h) ≤ h^{k+4} (κ^{2^{k+2}} h) ≤ h^{k+4} ≤ h^{k+3} = h · h^{k+2}
  have b := O.mul_le_mul_right _ _ h m h0
  have c := O.le_trans _ _ _ b (kpow K O h1 h hh h0 k)
  have d4 := O.mul_le_mul_right _ _ (pwR K h (k + 4)) c pz
  rw [K.one_mul] at d4
  have e5 : K.mul (pwR K h (k + 5)) (pwR K (K.add K.one (pwR K h (k + 4))) (2 * (4 * (2 * d) + 1)))
      = K.mul (K.mul (pwR K (K.add K.one (pwR K h (k + 4))) (2 * (4 * (2 * d) + 1))) h) (pwR K h (k + 4)) := by
    show K.mul (K.mul (pwR K h (k + 4)) h) _ = _; lib_ring
  rw [e5] at a
  have f := ConeBound.pw_anti K O h1 h h0 hl (k + 4) (k + 3) (Nat.le_succ _)
  have e6 : K.mul h (pwR K h (k + 2)) = pwR K h (k + 3) := by show _ = K.mul (pwR K h (k + 2)) h; rw [K.mul_comm]
  rw [e6]
  exact O.le_trans _ _ _ a (O.le_trans _ _ _ d4 f)

theorem kappa_ineqK (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (k : Nat) :
    O.le (K.add K.one (pwR K h (k + 7))) (K.mul (K.add K.one (pwR K h (k + 4))) (K.add K.one (K.neg (pwR K h (k + 7))))) := by
  have hl := hle_one K O h1 h hh h0
  have e2 : K.add (pwR K h (k + 7)) (pwR K h (k + 7)) = pwR K h (k + 6) := dbl K h hh (k + 6)
  have e23 : K.mul (pwR K h (k + 4)) (pwR K h (k + 7)) = pwR K h ((k + 4) + (k + 7)) := (GKS.pwR_add K h (k + 4) (k + 7)).symm
  have e11 : K.add (pwR K h (k + 6)) (pwR K h (k + 6)) = pwR K h (k + 5) := dbl K h hh (k + 5)
  have X : O.le (K.add (pwR K h (k + 6)) (pwR K h ((k + 4) + (k + 7)))) (pwR K h (k + 4)) := by
    have a := O.add_le_add _ _ _ _ (O.le_refl (pwR K h (k + 6)))
      (ConeBound.pw_anti K O h1 h h0 hl ((k + 4) + (k + 7)) (k + 6) (Nat.le.intro (show (k + 6) + (k + 5) = (k + 4) + (k + 7) by lib_nat)))
    rw [e11] at a
    exact O.le_trans _ _ _ a (ConeBound.pw_anti K O h1 h h0 hl (k + 5) (k + 4) (Nat.le_succ _))
  have br := ChiBound.sub_nonpos K O _ _ X
  have br0 : O.le K.zero (K.add (pwR K h (k + 4)) (K.neg (K.add (pwR K h (k + 6)) (pwR K h ((k + 4) + (k + 7)))))) := by
    have := ChiBound.neg_le K O _ _ br
    have e : K.neg K.zero = K.zero := by
      have := DetChain.add_neg' K K.zero; rw [DetChain.add_zero'] at this; exact this
    rw [e] at this
    have e' : K.neg (K.add (K.add (pwR K h (k + 6)) (pwR K h ((k + 4) + (k + 7)))) (K.neg (pwR K h (k + 4))))
        = K.add (pwR K h (k + 4)) (K.neg (K.add (pwR K h (k + 6)) (pwR K h ((k + 4) + (k + 7))))) := by lib_ring
    rw [e'] at this; exact this
  have eq : K.mul (K.add K.one (pwR K h (k + 4))) (K.add K.one (K.neg (pwR K h (k + 7))))
      = K.add (K.add K.one (pwR K h (k + 7))) (K.add (pwR K h (k + 4))
          (K.neg (K.add (K.add (pwR K h (k + 7)) (pwR K h (k + 7))) (K.mul (pwR K h (k + 4)) (pwR K h (k + 7)))))) := by lib_ring
  rw [eq, e2, e23]
  have := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (pwR K h (k + 7)))) br0
  rw [DetChain.add_zero'] at this; exact this

section Norm
variable (F : OField.OF K O)

/-- **Normalisation (k):** for a weight 1 + v with |v| ≤ ε = 2^{-(k+7)}, s = 1/(1 + ε), κ = 1 + 2^{-(k+4)}, m = 1/κ give every
  scalar hypothesis of GapZd.gap_Zd on (c₀, f) = (s, s v). -/
theorem norm_okK (k : Nat) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) :
    let e := pwR K h (k + 7)
    let s := F.inv (K.add K.one e)
    let κ := K.add K.one (pwR K h (k + 4))
    let m := F.inv κ
    (O.le K.zero s ∧ O.le s K.one) ∧ (O.le K.zero m ∧ O.le m K.one) ∧ O.le K.one κ ∧ K.mul κ m = K.one ∧
    ∀ v, O.le (K.neg e) v → O.le v e →
      (O.le m (K.add s (K.mul s v)) ∧ O.le (K.add s (K.mul s v)) K.one) ∧
      (O.le (K.neg e) (K.mul s v) ∧ O.le (K.mul s v) e) := by
  intro e s κ m
  have pe : O.le K.zero e := AreaLower.pw_nn K O h h0 h1 (k + 7)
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
  have K1 : O.le K.one κ := ge1 _ (AreaLower.pw_nn K O h h0 h1 (k + 4))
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
    rw [l, r]; exact kappa_ineqK K O h1 h hh h0 k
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

end GapInputsK

#print axioms GapInputsK.hxyK
#print axioms GapInputsK.kpow
#print axioms GapInputsK.hsmallK
#print axioms GapInputsK.kappa_ineqK
#print axioms GapInputsK.norm_okK
