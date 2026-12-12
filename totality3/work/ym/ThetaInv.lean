/-
  ym/ThetaInv — T45C-g5 step 6a-2: the two-sided torus time reflection θ' (exchanges mirrorPairs H, conjugations
  of every time-like link, MirrorBsL.bsT2 H) on the link matrices, and θ'∘θ' = id on every link matrix entry.
  (The one-sided reflection LatEv.ρL conjugates only the upper links, so ρL∘ρL conjugates the time-like links.)
  With link coordinates (t, c₁, c₂, c₃, μ), a < H the lower time, b its mirror:
    ev2_lo, ev2_hi     time-like:  U_(a,0) ↦ (U_(b,0))*,  U_(b,0) ↦ (U_(a,0))*      (a + b + 1 = 2H)
    ev2_sl, ev2_sh     space-like: U_(a,μ) ↦ U_(b,μ),     U_(b,μ) ↦ U_(a,μ)          (0 < a, a + b = 2H)
    ev2_plane          space-like at a = 0 or a = H: fixed
    inv_time_lo/hi, inv_space_lo/hi, inv_plane    θ'∘θ' = id on the entries
    ev2_agree_lo       θ' and the one-sided θ agree on the lower time-like links
  Lean 4 core only, no axioms.
-/
import ym.LatEv
import ym.MirrorBsL

namespace ThetaInv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg TorusRefl SwapPair MirrorNd MirrorMem
  MirrorBs MirrorBsL ThetaDep ThetaEv LatEv

/-- the evaluation composed with the two-sided reflection -/
def ρL2 (N H : Nat) (ρ : Nat → Q) : Nat → Q := ρθ N (mirrorPairs H) (bsT2 H) ρ

theorem tau_pair_b (H a b : Nat) (h : (a, b) ∈ mirrorPairs H) : tauL (mirrorPairs H) b = a := by
  obtain ⟨hab, l₁, l₂, e, h₁, h₂⟩ := mirror_split H a b h
  rw [e]; exact tauL_pair_b a b hab l₁ l₂ h₁ h₂

theorem not_bsTL_space (H b c1 c2 c3 μ : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) : ∀ x, x ∈ bsTL H → x ≠ idxL H b c1 c2 c3 μ := fun x hx ex => by
  obtain ⟨a, d1, d2, d3, _, k1, k2, k3, ea⟩ := bsTL_rep H x hx
  rw [ea] at ex
  exact hμ0 (idxL_inj H a d1 d2 d3 0 b c1 c2 c3 μ k1 k2 k3 four_pos h1 h2 h3 hμ ex).2.2.2.2.symm

theorem not_bsT2_space (H b c1 c2 c3 μ : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) : ∀ x, x ∈ bsT2 H → x ≠ idxL H b c1 c2 c3 μ := fun x hx => by
  cases TorusRefl.mem_app_or x (bsT H) (bsTL H) hx with
  | inl h => exact not_bsT_space H b c1 c2 c3 μ hμ0 hμ h1 h2 h3 x h
  | inr h => exact not_bsTL_space H b c1 c2 c3 μ hμ0 hμ h1 h2 h3 x h

/-- a conjugated link of the two-sided list: the evaluation is the conjugate of the mirror -/
theorem ev2_star (N H : Nat) (ρ : Nat → Q) (d : Nat) (hm : tauL (mirrorPairs H) d ∈ bsT2 H)
    (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H ρ) (cmVar N (d * (2 * N * N))) i j =
      qStar (evCM ρ (cmVar N (tauL (mirrorPairs H) d * (2 * N * N)))) i j := by
  obtain ⟨l₁, l₂, eb, k₁, k₂⟩ := elem_split _ (bsT2 H) hm (ndp_bsT2 H)
  have h := ev_link_star N (mirrorPairs H) l₁ l₂ (ps_ne H) ρ d k₁ k₂ i j hi hj
  rw [← eb] at h
  exact h

/-- **a lower time-like link goes to the conjugate of its mirror** -/
theorem ev2_lo (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 : Nat) (ha : a < H) (e : a + b + 1 = 2 * H)
    (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H ρ) (cmVar N (idxL H a c1 c2 c3 0 * (2 * N * N))) i j =
      qStar (evCM ρ (cmVar N (idxL H b c1 c2 c3 0 * (2 * N * N)))) i j := by
  have hp := mirror_mem H a b c1 c2 c3 0 h1 h2 h3 four_pos (tpairs_time H a b ha e)
  have ht := tau_pair H _ _ hp
  have hm : tauL (mirrorPairs H) (idxL H a c1 c2 c3 0) ∈ bsT2 H := by
    rw [ht]; exact MirrorMem.mem_app_l _ (bsT H) (bsTL H) (mem_bsT H a b c1 c2 c3 h1 h2 h3 (tp_complete H a b ha e))
  have h := ev2_star N H ρ _ hm i j hi hj
  rw [ht] at h
  exact h

/-- **an upper time-like link goes to the conjugate of its mirror** -/
theorem ev2_hi (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 : Nat) (ha : a < H) (e : a + b + 1 = 2 * H)
    (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H ρ) (cmVar N (idxL H b c1 c2 c3 0 * (2 * N * N))) i j =
      qStar (evCM ρ (cmVar N (idxL H a c1 c2 c3 0 * (2 * N * N)))) i j := by
  have hp := mirror_mem H a b c1 c2 c3 0 h1 h2 h3 four_pos (tpairs_time H a b ha e)
  have ht := tau_pair_b H _ _ hp
  have hm : tauL (mirrorPairs H) (idxL H b c1 c2 c3 0) ∈ bsT2 H := by
    rw [ht]; exact MirrorMem.mem_app_r _ (bsT H) (bsTL H) (mem_bsTL H a b c1 c2 c3 h1 h2 h3 (tp_complete H a b ha e))
  have h := ev2_star N H ρ _ hm i j hi hj
  rw [ht] at h
  exact h

/-- **a lower space-like link goes to its mirror** -/
theorem ev2_sl (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 μ : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H)
    (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H ρ) (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j =
      evCM ρ (cmVar N (idxL H b c1 c2 c3 μ * (2 * N * N))) i j := by
  have hp := mirror_mem H a b c1 c2 c3 μ h1 h2 h3 hμ (tpairs_space H a b μ (SMatLook.beq_f hμ0) h0 ha e)
  have ht := tau_pair H _ _ hp
  have h := ev_link_out N (mirrorPairs H) (bsT2 H) (ps_ne H) ρ (idxL H a c1 c2 c3 μ)
    (by rw [ht]; exact not_bsT2_space H b c1 c2 c3 μ hμ0 hμ h1 h2 h3) i j hi hj
  rw [ht] at h
  exact h

/-- **an upper space-like link goes to its mirror** -/
theorem ev2_sh (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 μ : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H)
    (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H ρ) (cmVar N (idxL H b c1 c2 c3 μ * (2 * N * N))) i j =
      evCM ρ (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j := by
  have hp := mirror_mem H a b c1 c2 c3 μ h1 h2 h3 hμ (tpairs_space H a b μ (SMatLook.beq_f hμ0) h0 ha e)
  have ht := tau_pair_b H _ _ hp
  have h := ev_link_out N (mirrorPairs H) (bsT2 H) (ps_ne H) ρ (idxL H b c1 c2 c3 μ)
    (by rw [ht]; exact not_bsT2_space H a c1 c2 c3 μ hμ0 hμ h1 h2 h3) i j hi hj
  rw [ht] at h
  exact h

/-- **a plane link is fixed** -/
theorem ev2_plane (N H : Nat) (ρ : Nat → Q) (a c1 c2 c3 μ : Nat) (ha : a = 0 ∨ a = H)
    (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H ρ) (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j =
      evCM ρ (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j := by
  have ht := tau_plane H a c1 c2 c3 μ hμ0 hμ ha h1 h2 h3
  have h := ev_link_out N (mirrorPairs H) (bsT2 H) (ps_ne H) ρ (idxL H a c1 c2 c3 μ)
    (by rw [ht]; exact not_bsT2_space H a c1 c2 c3 μ hμ0 hμ h1 h2 h3) i j hi hj
  rw [ht] at h
  exact h

theorem neg_neg (x : Q) : ratR.neg (ratR.neg x) = x := by lib_ring

theorem star_star (M : CQ) (i j : Nat) : qStar (qStar M) i j = M i j := by
  show ((M i j).1, ratR.neg (ratR.neg (M i j).2)) = M i j
  rw [neg_neg]

/-- **θ'∘θ' = id on a lower time-like link** -/
theorem inv_time_lo (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 : Nat) (ha : a < H) (e : a + b + 1 = 2 * H)
    (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H (ρL2 N H ρ)) (cmVar N (idxL H a c1 c2 c3 0 * (2 * N * N))) i j =
      evCM ρ (cmVar N (idxL H a c1 c2 c3 0 * (2 * N * N))) i j := by
  rw [ev2_lo N H (ρL2 N H ρ) a b c1 c2 c3 ha e h1 h2 h3 i j hi hj]
  show ((evCM (ρL2 N H ρ) (cmVar N (idxL H b c1 c2 c3 0 * (2 * N * N))) j i).1,
    ratR.neg (evCM (ρL2 N H ρ) (cmVar N (idxL H b c1 c2 c3 0 * (2 * N * N))) j i).2) = _
  rw [ev2_hi N H ρ a b c1 c2 c3 ha e h1 h2 h3 j i hj hi]
  exact star_star _ i j

/-- **θ'∘θ' = id on an upper time-like link** -/
theorem inv_time_hi (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 : Nat) (ha : a < H) (e : a + b + 1 = 2 * H)
    (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H (ρL2 N H ρ)) (cmVar N (idxL H b c1 c2 c3 0 * (2 * N * N))) i j =
      evCM ρ (cmVar N (idxL H b c1 c2 c3 0 * (2 * N * N))) i j := by
  rw [ev2_hi N H (ρL2 N H ρ) a b c1 c2 c3 ha e h1 h2 h3 i j hi hj]
  show ((evCM (ρL2 N H ρ) (cmVar N (idxL H a c1 c2 c3 0 * (2 * N * N))) j i).1,
    ratR.neg (evCM (ρL2 N H ρ) (cmVar N (idxL H a c1 c2 c3 0 * (2 * N * N))) j i).2) = _
  rw [ev2_lo N H ρ a b c1 c2 c3 ha e h1 h2 h3 j i hj hi]
  exact star_star _ i j

/-- **θ'∘θ' = id on a lower space-like link** -/
theorem inv_space_lo (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 μ : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H)
    (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H (ρL2 N H ρ)) (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j =
      evCM ρ (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j := by
  rw [ev2_sl N H (ρL2 N H ρ) a b c1 c2 c3 μ h0 ha e hμ0 hμ h1 h2 h3 i j hi hj]
  exact ev2_sh N H ρ a b c1 c2 c3 μ h0 ha e hμ0 hμ h1 h2 h3 i j hi hj

/-- **θ'∘θ' = id on an upper space-like link** -/
theorem inv_space_hi (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 μ : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H)
    (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H (ρL2 N H ρ)) (cmVar N (idxL H b c1 c2 c3 μ * (2 * N * N))) i j =
      evCM ρ (cmVar N (idxL H b c1 c2 c3 μ * (2 * N * N))) i j := by
  rw [ev2_sh N H (ρL2 N H ρ) a b c1 c2 c3 μ h0 ha e hμ0 hμ h1 h2 h3 i j hi hj]
  exact ev2_sl N H ρ a b c1 c2 c3 μ h0 ha e hμ0 hμ h1 h2 h3 i j hi hj

/-- **θ'∘θ' = id on a plane link** -/
theorem inv_plane (N H : Nat) (ρ : Nat → Q) (a c1 c2 c3 μ : Nat) (ha : a = 0 ∨ a = H)
    (hμ0 : μ ≠ 0) (hμ : μ < 4) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H (ρL2 N H ρ)) (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j =
      evCM ρ (cmVar N (idxL H a c1 c2 c3 μ * (2 * N * N))) i j := by
  rw [ev2_plane N H (ρL2 N H ρ) a c1 c2 c3 μ ha hμ0 hμ h1 h2 h3 i j hi hj]
  exact ev2_plane N H ρ a c1 c2 c3 μ ha hμ0 hμ h1 h2 h3 i j hi hj

/-- **θ' and the one-sided θ agree on the lower time-like links** -/
theorem ev2_agree_lo (N H : Nat) (ρ : Nat → Q) (a b c1 c2 c3 : Nat) (ha : a < H) (e : a + b + 1 = 2 * H)
    (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρL2 N H ρ) (cmVar N (idxL H a c1 c2 c3 0 * (2 * N * N))) i j =
      evCM (ρL N H ρ) (cmVar N (idxL H a c1 c2 c3 0 * (2 * N * N))) i j := by
  rw [ev2_lo N H ρ a b c1 c2 c3 ha e h1 h2 h3 i j hi hj, ev_time N H ρ a b c1 c2 c3 ha e h1 h2 h3 i j hi hj]

end ThetaInv

#print axioms ThetaInv.tau_pair_b
#print axioms ThetaInv.not_bsTL_space
#print axioms ThetaInv.not_bsT2_space
#print axioms ThetaInv.ev2_star
#print axioms ThetaInv.ev2_lo
#print axioms ThetaInv.ev2_hi
#print axioms ThetaInv.ev2_sl
#print axioms ThetaInv.ev2_sh
#print axioms ThetaInv.ev2_plane
#print axioms ThetaInv.neg_neg
#print axioms ThetaInv.star_star
#print axioms ThetaInv.inv_time_lo
#print axioms ThetaInv.inv_time_hi
#print axioms ThetaInv.inv_space_lo
#print axioms ThetaInv.inv_space_hi
#print axioms ThetaInv.inv_plane
#print axioms ThetaInv.ev2_agree_lo
