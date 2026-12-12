/-
  ym/LatEv — T45C-g7d step 2f: the torus time reflection on the link matrices.  ρL ρ is the evaluation ρ composed
  with the reflection (exchanges mirrorPairs H, conjugations bsT H).  With link coordinates (t, c₁, c₂, c₃, μ):
    ev_time    time-like, t = a < H, a + b + 1 = 2H:   U_(a,0) at ρL = (U_(b,0) at ρ)*
    ev_space   space-like, 0 < a < H, a + b = 2H:      U_(a,μ) at ρL = U_(b,μ) at ρ
    ev_plane   space-like, a = 0 or a = H:              U_(a,μ) at ρL = U_(a,μ) at ρ
  Lean 4 core only, no axioms.
-/
import ym.ThetaEv
import ym.MirrorBs

namespace LatEv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg TorusRefl SwapPair MirrorNd MirrorMem
  MirrorBs ThetaDep ThetaEv

/-- the evaluation composed with the torus time reflection -/
def ρL (N H : Nat) (ρ : Nat → Q) : Nat → Q := ρθ N (mirrorPairs H) (bsT H) ρ

theorem ps_ne (H : Nat) : ∀ p, p ∈ mirrorPairs H → p.1 ≠ p.2 := fun p hp => SwapBlk.ne_of_lt'' (pairs_ok H p hp).1

theorem tau_pair (H a b : Nat) (h : (a, b) ∈ mirrorPairs H) : tauL (mirrorPairs H) a = b := by
  obtain ⟨hab, l₁, l₂, e, h₁, h₂⟩ := mirror_split H a b h
  rw [e]; exact tauL_pair_a a b hab l₁ l₂ h₁ h₂

/-- the end points of the mirror pairs with their time coordinates -/
theorem ends_rep (H e : Nat) (he : e ∈ ends (mirrorPairs H)) : ∃ c1 c2 c3 μ t, c1 < 2 * H ∧ c2 < 2 * H ∧ c3 < 2 * H ∧
    μ < 4 ∧ t ∈ ends (tpairs H μ) ∧ e = idxL H t c1 c2 c3 μ := by
  rw [mirror_eq] at he
  obtain ⟨c1, h1, he1⟩ := mem_ends_flat _ e _ he
  obtain ⟨c2, h2, he2⟩ := mem_ends_flat _ e _ he1
  obtain ⟨c3, h3, he3⟩ := mem_ends_flat _ e _ he2
  obtain ⟨μ, hμ, he4⟩ := mem_ends_flat _ e _ he3
  have he5 : e ∈ ends ((tpairs H μ).map fun q => (idxL H q.1 c1 c2 c3 μ, idxL H q.2 c1 c2 c3 μ)) := he4
  rw [ends_map (fun t => idxL H t c1 c2 c3 μ)] at he5
  obtain ⟨t, ht, et⟩ := mem_map_inv _ e _ he5
  exact ⟨c1, c2, c3, μ, t, mem_range' h1, mem_range' h2, mem_range' h3, mem_range' hμ, ht, et⟩

/-- a plane link (time 0 or H, space-like) is no end point of a mirror pair -/
theorem not_end_plane (H a c1 c2 c3 μ : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (ha : a = 0 ∨ a = H)
    (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) : ¬ idxL H a c1 c2 c3 μ ∈ ends (mirrorPairs H) := fun hm => by
  obtain ⟨d1, d2, d3, ν, t, k1, k2, k3, kν, ht, et⟩ := ends_rep H _ hm
  obtain ⟨eat, _, _, _, eμ⟩ := idxL_inj H a c1 c2 c3 μ t d1 d2 d3 ν h1 h2 h3 hμ k1 k2 k3 kν et
  rw [← eμ, ← eat] at ht
  unfold tpairs at ht
  rw [SMatLook.beq_f hμ0] at ht
  obtain ⟨p, hp, ep⟩ := ends_mem (sp H) a ht
  have q := sp_mem H p hp
  cases ha with
  | inl h0 =>
    rw [h0] at ep
    cases ep with
    | inl e => rw [← e] at q; exact Nat.lt_irrefl 0 q.1
    | inr e => rw [← e] at q; exact Nat.lt_irrefl 0 (Nat.lt_trans q.1 (Nat.lt_trans q.2.1 q.2.2.1))
  | inr hH =>
    rw [hH] at ep
    cases ep with
    | inl e => rw [← e] at q; exact Nat.lt_irrefl H q.2.1
    | inr e => rw [← e] at q; exact Nat.lt_irrefl H q.2.2.1

theorem tau_plane (H a c1 c2 c3 μ : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (ha : a = 0 ∨ a = H)
    (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) :
    tauL (mirrorPairs H) (idxL H a c1 c2 c3 μ) = idxL H a c1 c2 c3 μ :=
  tauL_out _ _ (fun p hp => ⟨fun e => not_end_plane H a c1 c2 c3 μ hμ0 hμ ha h1 h2 h3 (e ▸ mem_ends1 p _ hp),
    fun e => not_end_plane H a c1 c2 c3 μ hμ0 hμ ha h1 h2 h3 (e ▸ mem_ends2 p _ hp)⟩)

/-- a space-like link is not conjugated -/
theorem not_bsT_space (H b c1 c2 c3 μ : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) : ∀ x, x ∈ bsT H → x ≠ idxL H b c1 c2 c3 μ := fun x hx ex => by
  obtain ⟨b', d1, d2, d3, _, _, k1, k2, k3, eb⟩ := bsT_rep H x hx
  rw [eb] at ex
  exact hμ0 (idxL_inj H b' d1 d2 d3 0 b c1 c2 c3 μ k1 k2 k3 four_pos h1 h2 h3 hμ ex).2.2.2.2.symm

/-- **a lower space-like link goes to its mirror** -/
theorem ev_space (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 μ : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H)
    (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL N H ρ) (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j =
      evCM ρ (cmVar N (idxL H b c1 c2 c3 μ * (2 * N * N))) i j := by
  have hp := mirror_mem H a b c1 c2 c3 μ h1 h2 h3 hμ (tpairs_space H a b μ (SMatLook.beq_f hμ0) h0 ha e)
  have ht := tau_pair H _ _ hp
  have h := ev_link_out N (mirrorPairs H) (bsT H) (ps_ne H) ρ (idxL H a c1 c2 c3 μ)
    (by rw [ht]; exact not_bsT_space H b c1 c2 c3 μ hμ0 hμ h1 h2 h3) i j hi hj
  rw [ht] at h
  exact h

/-- **a plane link is fixed** -/
theorem ev_plane (N H : Nat) (ρ : Nat → Q) (a c1 c2 c3 μ : Nat) (ha : a = 0 ∨ a = H)
    (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL N H ρ) (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j =
      evCM ρ (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j := by
  have ht := tau_plane H a c1 c2 c3 μ hμ0 hμ ha h1 h2 h3
  have h := ev_link_out N (mirrorPairs H) (bsT H) (ps_ne H) ρ (idxL H a c1 c2 c3 μ)
    (by rw [ht]; exact not_bsT_space H a c1 c2 c3 μ hμ0 hμ h1 h2 h3) i j hi hj
  rw [ht] at h
  exact h

/-- **a lower time-like link goes to the conjugate of its mirror** -/
theorem ev_time (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 : Nat) (ha : a < H) (e : a + b + 1 = 2 * H)
    (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL N H ρ) (cmVar N (idxL H a c1 c2 c3 0 * (2 * N * N))) i j =
      qStar (evCM ρ (cmVar N (idxL H b c1 c2 c3 0 * (2 * N * N)))) i j := by
  have hp := mirror_mem H a b c1 c2 c3 0 h1 h2 h3 four_pos (tpairs_time H a b ha e)
  have ht := tau_pair H _ _ hp
  have hm : idxL H b c1 c2 c3 0 ∈ bsT H := mem_bsT H a b c1 c2 c3 h1 h2 h3 (tp_complete H a b ha e)
  obtain ⟨l₁, l₂, eb, k₁, k₂⟩ := elem_split _ (bsT H) hm (ndp_bsT H)
  have h := ev_link_star N (mirrorPairs H) l₁ l₂ (ps_ne H) ρ (idxL H a c1 c2 c3 0)
    (by rw [ht]; exact k₁) (by rw [ht]; exact k₂) i j hi hj
  rw [ht, ← eb] at h
  exact h

end LatEv

#print axioms LatEv.ps_ne
#print axioms LatEv.tau_pair
#print axioms LatEv.ends_rep
#print axioms LatEv.not_end_plane
#print axioms LatEv.tau_plane
#print axioms LatEv.not_bsT_space
#print axioms LatEv.ev_space
#print axioms LatEv.ev_plane
#print axioms LatEv.ev_time
