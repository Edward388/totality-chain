/-
  ym/MirrorLink — T45C-g5 step b3: the time reflection on every link of the periodic box (lower, upper and plane
  links), as the exchange list mirrorPairs H.  For a time-like link at time t the mirror is at u with
  t + u + 1 = 2H; for a space-like link it is at u with t + u = 2H, or u = t = 0 (the planes 0 and H are fixed).
    tau_pair_b    an upper end of a mirror pair goes to its lower end
    comp_of_lt    t < n ⇒ ∃ k, t + k + 1 = n
    comp_of_le    t ≤ n ⇒ ∃ k, t + k = n
    mirror_t      time-like links
    mirror_s      space-like links
    shift_link    the time translation cyc (SL H) n moves a link from time t to rho n t
  Lean 4 core only, no axioms.
-/
import ym.LatEv
import ym.TimeShift

namespace MirrorLink

open TorusRefl SwapPair MirrorNd MirrorMem LatEv

theorem tau_pair_b (H a b : Nat) (h : (a, b) ∈ mirrorPairs H) : tauL (mirrorPairs H) b = a := by
  obtain ⟨hab, l₁, l₂, e, h₁, h₂⟩ := mirror_split H a b h
  rw [e]; exact tauL_pair_b a b hab l₁ l₂ h₁ h₂

theorem comp_of_le {t n : Nat} (h : t ≤ n) : ∃ k, t + k = n := Nat.le.dest h

theorem comp_of_lt {t n : Nat} (h : t < n) : ∃ k, t + k + 1 = n := by
  obtain ⟨k, e⟩ := Nat.le.dest h
  exact ⟨k, by rw [Nat.add_assoc, Nat.add_comm k 1, ← Nat.add_assoc]; exact e⟩

theorem pos_of_ne : ∀ n : Nat, n ≠ 0 → 0 < n
  | 0, h => absurd rfl h
  | n + 1, _ => Nat.succ_pos n

theorem two_H (H : Nat) : 2 * H = H + H := by lib_nat

/-- t ≥ H and t + k + 1 = 2H ⇒ k < H -/
theorem lt_of_comp1 {H t k : Nat} (ht : H ≤ t) (e : t + k + 1 = 2 * H) : k < H := by
  cases Nat.lt_or_ge k H with
  | inl h => exact h
  | inr h =>
    have a := Nat.add_le_add ht h
    rw [← two_H, ← e] at a
    exact absurd a (Nat.not_succ_le_self _)

/-- t > H and t + k = 2H ⇒ k < H -/
theorem lt_of_comp0 {H t k : Nat} (ht : H < t) (e : t + k = 2 * H) : k < H := by
  cases Nat.lt_or_ge k H with
  | inl h => exact h
  | inr h =>
    have a := Nat.add_le_add (Nat.succ_le_of_lt ht) h
    rw [Nat.succ_add, ← two_H, ← e] at a
    exact absurd a (Nat.not_succ_le_self _)

/-- t < H and t + k = 2H ⇒ H < k -/
theorem gt_of_comp0 {H t k : Nat} (ht : t < H) (e : t + k = 2 * H) : H < k := by
  cases Nat.lt_or_ge H k with
  | inl h => exact h
  | inr h =>
    have a := Nat.add_lt_add_of_lt_of_le ht h
    rw [← two_H, ← e] at a
    exact absurd a (Nat.lt_irrefl _)

/-- **the time reflection on a time-like link** -/
theorem mirror_t (H t c1 c2 c3 : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) :
    ∃ u, u < 2 * H ∧ t + u + 1 = 2 * H ∧ tauL (mirrorPairs H) (idxL H t c1 c2 c3 0) = idxL H u c1 c2 c3 0 := by
  obtain ⟨k, e⟩ := comp_of_lt ht
  have hk : k < 2 * H := Nat.le.intro (show k + 1 + t = 2 * H by rw [← e]; lib_nat)
  refine ⟨k, hk, e, ?_⟩
  cases Nat.lt_or_ge t H with
  | inl h =>
    exact tau_pair H _ _ (mirror_mem H t k c1 c2 c3 0 h1 h2 h3 (Nat.succ_pos 3) (tpairs_time H t k h e))
  | inr h =>
    have hkH : k < H := lt_of_comp1 h e
    have e' : k + t + 1 = 2 * H := by rw [Nat.add_comm k t]; exact e
    exact tau_pair_b H _ _ (mirror_mem H k t c1 c2 c3 0 h1 h2 h3 (Nat.succ_pos 3) (tpairs_time H k t hkH e'))

/-- **the time reflection on a space-like link** -/
theorem mirror_s (H t c1 c2 c3 μ : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (ht : t < 2 * H) (h1 : c1 < 2 * H)
    (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) :
    ∃ u, u < 2 * H ∧ (t + u = 2 * H ∨ (t = 0 ∧ u = 0)) ∧
      tauL (mirrorPairs H) (idxL H t c1 c2 c3 μ) = idxL H u c1 c2 c3 μ := by
  cases Nat.decEq t 0 with
  | isTrue e0 =>
    refine ⟨0, by rw [e0] at ht; exact ht, Or.inr ⟨e0, rfl⟩, ?_⟩
    rw [e0]; exact tau_plane H 0 c1 c2 c3 μ hμ0 hμ (Or.inl rfl) h1 h2 h3
  | isFalse n0 =>
    cases Nat.decEq t H with
    | isTrue eH =>
      refine ⟨H, by rw [eH] at ht; exact ht, Or.inl (by rw [eH, two_H]), ?_⟩
      rw [eH]; exact tau_plane H H c1 c2 c3 μ hμ0 hμ (Or.inr rfl) h1 h2 h3
    | isFalse nH =>
      obtain ⟨k, e⟩ := comp_of_le (Nat.le_of_lt ht)
      have t0 : 0 < t := pos_of_ne _ n0
      have hk : k < 2 * H := by
        cases Nat.lt_or_ge k (2 * H) with
        | inl h => exact h
        | inr h =>
          have a := Nat.add_lt_add_of_lt_of_le t0 h
          rw [Nat.zero_add, e] at a
          exact absurd a (Nat.lt_irrefl _)
      refine ⟨k, hk, Or.inl e, ?_⟩
      cases Nat.lt_or_ge t H with
      | inl h =>
        exact tau_pair H _ _ (mirror_mem H t k c1 c2 c3 μ h1 h2 h3 hμ
          (tpairs_space H t k μ (SMatLook.beq_f hμ0) t0 h e))
      | inr h =>
        have htH : H < t := by
          cases Nat.lt_or_ge H t with
          | inl h' => exact h'
          | inr h' => exact absurd (Nat.le_antisymm h' h) nH
        have hkH : k < H := lt_of_comp0 htH e
        have k0 : 0 < k := by
          cases Nat.decEq k 0 with
          | isFalse nk => exact pos_of_ne _ nk
          | isTrue ek =>
            rw [ek, Nat.add_zero] at e
            rw [e] at ht; exact absurd ht (Nat.lt_irrefl _)
        have e' : k + t = 2 * H := by rw [Nat.add_comm]; exact e
        exact tau_pair_b H _ _ (mirror_mem H k t c1 c2 c3 μ h1 h2 h3 hμ
          (tpairs_space H k t μ (SMatLook.beq_f hμ0) k0 hkH e'))

/-- the size of one time slice -/
def SL (H : Nat) : Nat := (2 * H) * ((2 * H) * ((2 * H) * 4))

/-- **the time translation on a link**: (t, c₁, c₂, c₃, μ) ↦ (rho n t, c₁, c₂, c₃, μ) -/
theorem shift_link (H n t c1 c2 c3 μ : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (hμ : μ < 4) :
    tauL (TimeShift.cyc (SL H) n) (idxL H t c1 c2 c3 μ) = idxL H (TimeShift.rho n t) c1 c2 c3 μ := by
  rw [idx_split, idx_split]
  exact TimeShift.cyc_val (SL H) t (restL H c1 c2 c3 μ) (rest_lt H c1 c2 c3 μ h1 h2 h3 hμ) n

end MirrorLink

#print axioms MirrorLink.tau_pair_b
#print axioms MirrorLink.comp_of_le
#print axioms MirrorLink.comp_of_lt
#print axioms MirrorLink.lt_of_comp1
#print axioms MirrorLink.lt_of_comp0
#print axioms MirrorLink.gt_of_comp0
#print axioms MirrorLink.mirror_t
#print axioms MirrorLink.mirror_s
#print axioms MirrorLink.shift_link
