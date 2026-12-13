/-
  ym/ThetaShift — T45C-g5 step g5-8: the time reflection θ (LatEv.ρL, box H = K + 1) and the time translation S
  (TransW.ρS, t ↦ t + 1 mod 2H) satisfy S θ S = θ on the links below the reflection plane:
      ρS (ρL (ρS ρ)) v = ρL ρ v     for every variable v of a link at time t with t + 1 < H.
  Equivalently S^k θ(S^m F) ≡ θ(S^(m−k) F) for observables F low in the box, which is what is needed to build the
  time-indexed observable O t of a finite family (O t = S^t F₀ below the plane, θ S^(2H−1−t) F₀ above) for
  ym/ObsForm.  The proof is per link: a time-like link t goes to the conjugate of the mirror 2H − 1 − t on both sides
  (θ conjugates through stD, which is block-local: stD_block); a space-like link t > 0 goes to 2H − t; the space-like
  link at t = 0 is fixed (it passes through 1 ↦ 2H − 1 ↦ 0).
    sS_var          ρS ρ (e B + r) = ρ (σ e B + r)
    stD_block       the conjugation of a block depends only on the values in that block
    theta_shift_var S θ S = θ on the variables of a low link
  Lean 4 core only, no axioms.
-/
import ym.TransW
import ym.ThetaAgree

namespace ThetaShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP ThetaDep ThetaEv TorusRefl SwapPair
  MirrorNd MirrorMem MirrorBs LatEv TransW ThetaVal

theorem sS_var (N K e r : Nat) (hr : r < 2 * N * N) (ρ : Nat → Q) :
    ρS N K ρ (e * (2 * N * N) + r) = ρ (tauL (TimeShift.cyc (MirrorLink.SL (K + 1)) (2 * K + 1)) e * (2 * N * N) + r) := by
  unfold ρS
  rw [ρθ_eq N _ [] (cyc_ne K) ρ e r hr]
  exact evP_V ρ _

/-- **the conjugation of a block depends only on the values in that block** -/
theorem stD_block (N d d' r : Nat) (hr : r < 2 * N * N) (ρ ρ' : Nat → Q)
    (h : ∀ s, s < 2 * N * N → ρ (d * (2 * N * N) + s) = ρ' (d' * (2 * N * N) + s)) :
    evP ρ (stD N d (d * (2 * N * N) + r)) = evP ρ' (stD N d' (d' * (2 * N * N) + r)) := by
  unfold stD
  rw [RevBlock.inB_dec (2 * N * N) d d r hr, RevBlock.beq_rfl, RevBlock.inB_dec (2 * N * N) d' d' r hr, RevBlock.beq_rfl]
  show evP ρ (HaarGenJ.shiftUp (d * (2 * N * N)) (sMat N (cmStar (cmVar N 0)) (d * (2 * N * N) + r - d * (2 * N * N)))) =
    evP ρ' (HaarGenJ.shiftUp (d' * (2 * N * N)) (sMat N (cmStar (cmVar N 0)) (d' * (2 * N * N) + r - d' * (2 * N * N))))
  rw [LibNatSub.add_sub_l, LibNatSub.add_sub_l, HaarGenJ.evP_up, HaarGenJ.evP_up]
  exact ThetaAgree.evP_vars (fun u => u < 2 * N * N) _ _
    (fun u hu => by
      show ρ (u + d * (2 * N * N)) = ρ' (u + d' * (2 * N * N))
      rw [Nat.add_comm u, Nat.add_comm u]; exact h u hu) _
    (ThetaVal.only_lt N _ (StarB0.only_sm N _))

theorem rho_succ (n c : Nat) (hc : c < n) : TimeShift.rho n c = c + 1 := (TimeShift.rho_all n).1 c hc

/-- a conjugated link through the split of bsT -/
theorem ev_star (N H d r : Nat) (hr : r < 2 * N * N) (hd : d ∈ bsT H) (ρ : Nat → Q) :
    evP ρ (sL N (bsT H) (d * (2 * N * N) + r)) = evP ρ (stD N d (d * (2 * N * N) + r)) := by
  obtain ⟨l₁, l₂, eb, k₁, k₂⟩ := elem_split _ (bsT H) hd (ndp_bsT H)
  rw [eb]
  exact sL_star N d r hr l₁ l₂ k₁ k₂ ρ

/-- **S θ S = θ on the variables of a link at time t with t + 1 < H** -/
theorem theta_shift_var (N K t c1 c2 c3 μ r : Nat) (ht : t + 1 < K + 1) (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1))
    (h3 : c3 < 2 * (K + 1)) (hμ : μ < 4) (hr : r < 2 * N * N) (ρ : Nat → Q) :
    ρS N K (ρL N (K + 1) (ρS N K ρ)) (idxL (K + 1) t c1 c2 c3 μ * (2 * N * N) + r) =
      ρL N (K + 1) ρ (idxL (K + 1) t c1 c2 c3 μ * (2 * N * N) + r) := by
  have hK2 : K + 1 ≤ 2 * (K + 1) := Nat.le.intro (show K + 1 + (K + 1) = 2 * (K + 1) by lib_nat)
  have ht2 : t + 1 < 2 * (K + 1) := Nat.lt_of_lt_of_le ht hK2
  have htK : t < 2 * K + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
    (Nat.le_trans (Nat.le_of_lt_succ ht) (Nat.le.intro (show K + (K + 1) = 2 * K + 1 by lib_nat)))
  have ht1 : t < K + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_of_lt ht)
  rw [sS_var N K _ r hr, MirrorLink.shift_link (K + 1) (2 * K + 1) t c1 c2 c3 μ h1 h2 h3 hμ, rho_succ _ _ htK]
  unfold ρL
  rw [ρθ_eq N _ _ (ps_ne (K + 1)) (ρS N K ρ) _ r hr, ρθ_eq N _ _ (ps_ne (K + 1)) ρ _ r hr]
  obtain ⟨k, ek⟩ := MirrorLink.comp_of_lt ht2
  -- ek : t + 1 + k + 1 = 2 * (K + 1)
  have hk : k < 2 * K + 1 := Nat.le.intro (show k + 1 + t = 2 * K + 1 from Nat.succ.inj
    ((show k + 1 + t + 1 = t + 1 + k + 1 by lib_nat).trans (ek.trans (show 2 * (K + 1) = 2 * K + 1 + 1 by lib_nat))))
  cases Nat.decEq μ 0 with
  | isTrue e0 =>
    subst e0
    have e1 : t + (k + 1) + 1 = 2 * (K + 1) := (show t + (k + 1) + 1 = t + 1 + k + 1 by lib_nat).trans ek
    have τ1 := tau_pair (K + 1) _ _ (mirror_mem (K + 1) (t + 1) k c1 c2 c3 0 h1 h2 h3 four_pos (tpairs_time (K + 1) (t + 1) k ht ek))
    have τ0 := tau_pair (K + 1) _ _ (mirror_mem (K + 1) t (k + 1) c1 c2 c3 0 h1 h2 h3 four_pos (tpairs_time (K + 1) t (k + 1) ht1 e1))
    rw [τ1, τ0]
    rw [ev_star N (K + 1) _ r hr (mem_bsT (K + 1) (t + 1) k c1 c2 c3 h1 h2 h3 (tp_complete (K + 1) (t + 1) k ht ek)),
      ev_star N (K + 1) _ r hr (mem_bsT (K + 1) t (k + 1) c1 c2 c3 h1 h2 h3 (tp_complete (K + 1) t (k + 1) ht1 e1))]
    refine stD_block N _ _ r hr _ _ (fun s hs => ?_)
    rw [sS_var N K _ s hs, MirrorLink.shift_link (K + 1) (2 * K + 1) k c1 c2 c3 0 h1 h2 h3 four_pos, rho_succ _ _ hk]
  | isFalse n0 =>
    have hμb : Nat.beq μ 0 = false := by
      cases e : Nat.beq μ 0 with
      | false => rfl
      | true => exact absurd (SMatLook.beq_t e) n0
    have e1 : t + 1 + (k + 1) = 2 * (K + 1) := (show t + 1 + (k + 1) = t + 1 + k + 1 by lib_nat).trans ek
    have τ1 := tau_pair (K + 1) _ _ (mirror_mem (K + 1) (t + 1) (k + 1) c1 c2 c3 μ h1 h2 h3 hμ
      (tpairs_space (K + 1) (t + 1) (k + 1) μ hμb (Nat.succ_pos t) ht e1))
    rw [τ1, sL_ev_out N _ r hr (bsT (K + 1)) (not_bsT_space (K + 1) (k + 1) c1 c2 c3 μ n0 hμ h1 h2 h3),
      sS_var N K _ r hr, MirrorLink.shift_link (K + 1) (2 * K + 1) (k + 1) c1 c2 c3 μ h1 h2 h3 hμ]
    cases t with
    | zero =>
      -- k + 1 = 2K + 1: the link returns to the plane t = 0
      have ek1 : k + 1 = 2 * K + 1 := Nat.succ.inj ((show k + 1 + 1 = 0 + 1 + k + 1 by lib_nat).trans
        (ek.trans (show 2 * (K + 1) = 2 * K + 1 + 1 by lib_nat)))
      rw [ek1, (TimeShift.rho_all (2 * K + 1)).2.1, tau_plane (K + 1) 0 c1 c2 c3 μ n0 hμ (Or.inl rfl) h1 h2 h3,
        sL_ev_out N _ r hr (bsT (K + 1)) (not_bsT_space (K + 1) 0 c1 c2 c3 μ n0 hμ h1 h2 h3)]
    | succ t0 =>
      have hk1 : k + 1 < 2 * K + 1 := Nat.le.intro (show k + 1 + 1 + t0 = 2 * K + 1 from Nat.succ.inj
        ((show k + 1 + 1 + t0 + 1 = t0 + 1 + 1 + k + 1 by lib_nat).trans (ek.trans (show 2 * (K + 1) = 2 * K + 1 + 1 by lib_nat))))
      have e2 : t0 + 1 + (k + 1 + 1) = 2 * (K + 1) := (show t0 + 1 + (k + 1 + 1) = t0 + 1 + 1 + k + 1 by lib_nat).trans ek
      have τ0 := tau_pair (K + 1) _ _ (mirror_mem (K + 1) (t0 + 1) (k + 1 + 1) c1 c2 c3 μ h1 h2 h3 hμ
        (tpairs_space (K + 1) (t0 + 1) (k + 1 + 1) μ hμb (Nat.succ_pos t0) ht1 e2))
      rw [rho_succ _ _ hk1, τ0, sL_ev_out N _ r hr (bsT (K + 1)) (not_bsT_space (K + 1) (k + 1 + 1) c1 c2 c3 μ n0 hμ h1 h2 h3)]

end ThetaShift

#print axioms ThetaShift.sS_var
#print axioms ThetaShift.stD_block
#print axioms ThetaShift.rho_succ
#print axioms ThetaShift.ev_star
#print axioms ThetaShift.theta_shift_var
