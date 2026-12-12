/-
  ym/LatSides — T45C-g7d step 5d: reflection positivity for the torus time reflection on polynomials.
  With n = nLinks H, B = 2N², the plane / lower / upper side lists of SideRules and the substitution
  sθ = ThetaDep.sθ N (mirrorPairs H) (bsT H):
    idx_ex      every link index below n is idxL H t c₁ c₂ c₃ μ with t, cᵢ < 2H, μ < 4
    blk_dec     blkOK B S (d·B + r) = true gives S.length ≤ d or nthB S d = true
    fix_plane   sθ fixes the variables of the plane links (and of the blocks beyond n)
    move_lower  sθ sends a variable of a lower link to a polynomial of the upper links
    lat_rp      ∫ F · F[sθ] ≥ 0 for every F in the variables of the plane and lower links
  Lean 4 core only, no axioms.
-/
import ym.RPPoly
import ym.SideRules
import ym.ThetaDep
import ym.LatEv
import ym.MirrorMem
import ym.MirrorNd

namespace LatSides

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI BlkDep ThetaDep TorusRefl
  SwapPair LatEv MirrorMem MirrorBs Sides SideRules Seeds Open.YangMillsC.RatORing

/-! ## link indices -/

theorem quot_lt {d x X r R : Nat} (e : d = x * R + r) (h : d < X * R) : x < X := by
  cases Nat.lt_or_ge x X with
  | inl hl => exact hl
  | inr hge =>
    have h1 : X * R ≤ d := by rw [e]; exact Nat.le_trans (RevBlock.mul_le_r R hge) (Nat.le_add_right _ _)
    exact absurd (Nat.lt_of_le_of_lt h1 h) (Nat.lt_irrefl _)

/-- the number of links as a product -/
def nL (H : Nat) : Nat := (2 * H) * ((2 * H) * ((2 * H) * ((2 * H) * 4)))

theorem nLinks_eq (H : Nat) : nLinks H = nL H := by
  have e : (2 * H) ^ 4 = 1 * (2 * H) * (2 * H) * (2 * H) * (2 * H) := rfl
  show (2 * H) ^ 4 * 4 = _
  rw [e]; unfold nL; lib_nat

theorem len_side (s : Nat → Nat → Bool) (H : Nat) : (sideL s H).length = nL H := by
  rw [len_sideL]; unfold nL; lib_nat

theorem two_pos (H : Nat) (hH : 0 < nL H) : 0 < 2 * H := by
  cases H with
  | zero => exact absurd hH (by decide)
  | succ H => show 0 < 2 * H + 1 + 1; exact Nat.succ_pos _

/-- **every link index below n is a coordinate index** -/
theorem idx_ex (H d : Nat) (hd : d < nL H) : ∃ t c1 c2 c3 μ, t < 2 * H ∧ c1 < 2 * H ∧ c2 < 2 * H ∧ c3 < 2 * H ∧
    μ < 4 ∧ d = idxL H t c1 c2 c3 μ := by
  have h2 := two_pos H (Nat.lt_of_le_of_lt (Nat.zero_le d) hd)
  obtain ⟨q1, μ, hμ, e1⟩ := dec_ex 4 (by decide) d
  obtain ⟨q2, c3, h3, e2⟩ := dec_ex (2 * H) h2 q1
  obtain ⟨q3, c2, h2', e3⟩ := dec_ex (2 * H) h2 q2
  obtain ⟨t, c1, h1, e4⟩ := dec_ex (2 * H) h2 q3
  have b1 : q1 < (2 * H) * (2 * H) * (2 * H) * (2 * H) :=
    quot_lt e1 (by rw [show (2 * H) * (2 * H) * (2 * H) * (2 * H) * 4 = nL H by unfold nL; lib_nat]; exact hd)
  have b2 : q2 < (2 * H) * (2 * H) * (2 * H) := quot_lt e2 b1
  have b3 : q3 < (2 * H) * (2 * H) := quot_lt e3 b2
  have b4 : t < 2 * H := quot_lt e4 b3
  refine ⟨t, c1, c2, c3, μ, b4, h1, h2', h3, hμ, ?_⟩
  rw [e1, e2, e3, e4]; rfl

theorem idx_lt (H t c1 c2 c3 μ : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (hμ : μ < 4) : idxL H t c1 c2 c3 μ < nL H := by
  have r := stack ht (stack h1 (stack h2 (stack h3 hμ)))
  have e1 : idxL H t c1 c2 c3 μ = t * (2 * H * (2 * H * (2 * H * 4))) + (c1 * (2 * H * (2 * H * 4)) +
      (c2 * (2 * H * 4) + (c3 * 4 + μ))) := by unfold idxL; lib_nat
  rw [e1]; exact r

/-! ## blocks -/

theorem nth_lt : ∀ (S : List Bool) (d : Nat), nthB S d = true → d < S.length
  | [], _, h => Bool.noConfusion h
  | _ :: _, 0, _ => Nat.succ_pos _
  | _ :: S, d + 1, h => Nat.succ_lt_succ (nth_lt S d h)

theorem blk_dec (B : Nat) : ∀ (S : List Bool) (d r : Nat), r < B → blkOK B S (d * B + r) = true →
    S.length ≤ d ∨ nthB S d = true
  | [], _, _, _, _ => Or.inl (Nat.zero_le _)
  | s :: S, 0, r, hr, h => by
    change cond (Nat.blt (0 * B + r) B) s (blkOK B S (0 * B + r - B)) = true at h
    rw [Nat.zero_mul, Nat.zero_add, HaarSwap.blt_t hr] at h
    exact Or.inr h
  | s :: S, d + 1, r, hr, h => by
    change cond (Nat.blt ((d + 1) * B + r) B) s (blkOK B S ((d + 1) * B + r - B)) = true at h
    have e : (d + 1) * B + r = B + (d * B + r) := by rw [TorusIdx.succ_mul']; lib_nat
    rw [e, HaarSwap.blt_f (Nat.le_add_right B _), LibNatSub.add_sub_l] at h
    cases blk_dec B S d r hr h with
    | inl hl => exact Or.inl (Nat.succ_le_succ hl)
    | inr hn => exact Or.inr hn

theorem blk_beyond (B : Nat) : ∀ (S : List Bool) (d r : Nat), r < B → S.length ≤ d → blkOK B S (d * B + r) = true
  | [], _, _, _, _ => rfl
  | _ :: _, 0, _, _, hl => absurd hl (Nat.not_succ_le_zero _)
  | s :: S, d + 1, r, hr, hl => by
    show cond (Nat.blt ((d + 1) * B + r) B) s (blkOK B S ((d + 1) * B + r - B)) = true
    have e : (d + 1) * B + r = B + (d * B + r) := by rw [TorusIdx.succ_mul']; lib_nat
    rw [e, HaarSwap.blt_f (Nat.le_add_right B _), LibNatSub.add_sub_l]
    exact blk_beyond B S d r hr (Nat.le_of_succ_le_succ hl)

/-! ## the end points beyond n -/

theorem ends_lt (H : Nat) : ∀ x, x ∈ ends (mirrorPairs H) → x < nL H := fun x hx => by
  obtain ⟨c1, c2, c3, μ, t, h1, h2, h3, hμ, ht, e⟩ := ends_rep H x hx
  have ho := MirrorNd.tpairs_lt H μ t ht
  rw [e]; exact idx_lt H t c1 c2 c3 μ ho h1 h2 h3 hμ

theorem bsT_lt (H : Nat) : ∀ x, x ∈ bsT H → x < nL H := fun x hx => by
  obtain ⟨b, c1, c2, c3, _, hb, h1, h2, h3, e⟩ := bsT_rep H x hx
  rw [e]; exact idx_lt H b c1 c2 c3 0 hb h1 h2 h3 four_pos

theorem not_end_ge (H d : Nat) (hd : nL H ≤ d) : ¬ d ∈ ends (mirrorPairs H) := fun hm =>
  absurd (Nat.lt_of_lt_of_le (ends_lt H d hm) hd) (Nat.lt_irrefl _)

theorem tau_fix (H d : Nat) (hn : ¬ d ∈ ends (mirrorPairs H)) : tauL (mirrorPairs H) d = d :=
  tauL_out d _ (fun p hp => ⟨fun e => hn (e ▸ mem_ends1 p _ hp), fun e => hn (e ▸ mem_ends2 p _ hp)⟩)

/-! ## the plane is fixed -/

theorem plane_rule (H t μ : Nat) (h : sP H t μ = true) : μ ≠ 0 ∧ (t = 0 ∨ t = H) := by
  unfold sP at h
  cases e1 : Nat.beq μ 0 <;> rw [e1] at h
  · refine ⟨Nat.ne_of_beq_eq_false e1, ?_⟩
    cases e2 : Nat.beq t 0 with
    | true => exact Or.inl (SMatLook.beq_t e2)
    | false =>
      rw [e2] at h
      exact Or.inr (SMatLook.beq_t h)
  · exact Bool.noConfusion h

/-- **sθ fixes the variables of the plane links** -/
theorem fix_plane (N H : Nat) (hB : 0 < 2 * N * N) (v : Nat)
    (hv : blkOK (2 * N * N) (sideL (sP H) H) v = true) :
    PEq (sθ N (mirrorPairs H) (bsT H) v) (mpV v) := by
  obtain ⟨d, r, hr, e⟩ := dec_ex (2 * N * N) hB v
  rw [e] at hv ⊢
  cases blk_dec _ _ d r hr hv with
  | inl hl =>
    rw [len_side] at hl
    exact sθ_fix N _ _ (ps_ne H) d r hr (tau_fix H d (not_end_ge H d hl))
      (fun b hb eb => absurd (Nat.lt_of_lt_of_le (bsT_lt H b hb) (eb ▸ hl)) (Nat.lt_irrefl _))
  | inr hn =>
    have hd := nth_lt _ d hn
    rw [len_side] at hd
    obtain ⟨t, c1, c2, c3, μ, ht, h1, h2, h3, hμ, ed⟩ := idx_ex H d hd
    rw [ed] at hn ⊢
    rw [nth_sideL _ H t c1 c2 c3 μ ht h1 h2 h3 hμ] at hn
    obtain ⟨hμ0, hpl⟩ := plane_rule H t μ hn
    exact sθ_fix N _ _ (ps_ne H) _ r hr (tau_fix H _ (not_end_plane H t c1 c2 c3 μ hμ0 hμ hpl h1 h2 h3))
      (not_bsT_space H t c1 c2 c3 μ hμ0 hμ h1 h2 h3)

/-! ## the lower links go up -/

theorem lower_rule (H t μ : Nat) (h : SideRules.sL H t μ = true) : (μ = 0 ∧ t < H) ∨ (μ ≠ 0 ∧ 0 < t ∧ t < H) := by
  unfold SideRules.sL at h
  cases e1 : Nat.beq μ 0 <;> cases e2 : Nat.blt t H <;> rw [e1, e2] at h
  · cases e3 : Nat.beq t 0 <;> rw [e3] at h <;> exact Bool.noConfusion h
  · cases e3 : Nat.beq t 0 with
    | true => rw [e3] at h; exact Bool.noConfusion h
    | false =>
      refine Or.inr ⟨Nat.ne_of_beq_eq_false e1, ?_, Nat.le_of_ble_eq_true e2⟩
      cases t with
      | zero => exact Bool.noConfusion e3
      | succ t => exact Nat.succ_pos t
  · exact Bool.noConfusion h
  · exact Or.inl ⟨SMatLook.beq_t e1, Nat.le_of_ble_eq_true e2⟩

theorem upper_t (H b : Nat) (hb : H ≤ b) : sR H b 0 = true := by
  unfold sR; rw [HaarSwap.blt_f hb]; rfl

theorem upper_s (H b μ : Nat) (hμ0 : μ ≠ 0) (hb : H < b) : sR H b μ = true := by
  unfold sR
  rw [HaarSwap.blt_f (Nat.le_of_lt hb), SMatLook.beq_f (Nat.ne_of_gt hb), SMatLook.beq_f hμ0]
  rfl

/-- **the mirror of a lower link is an upper link** -/
theorem lower_mirror (H t c1 c2 c3 μ : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (hμ : μ < 4) (hl : SideRules.sL H t μ = true) : ∃ b, b < 2 * H ∧ sR H b μ = true ∧
      tauL (mirrorPairs H) (idxL H t c1 c2 c3 μ) = idxL H b c1 c2 c3 μ := by
  cases lower_rule H t μ hl with
  | inl hT =>
    obtain ⟨eμ, htH⟩ := hT
    obtain ⟨k, ek⟩ := LibNatSub.le_ex htH
    have e : t + (H + k) + 1 = 2 * H := by rw [ek]; lib_nat
    have hq : (t, H + k) ∈ tpairs H μ := by rw [eμ]; exact tp_complete H t (H + k) htH e
    refine ⟨H + k, ?_, ?_, tau_pair H _ _ (mirror_mem H t (H + k) c1 c2 c3 μ h1 h2 h3 hμ hq)⟩
    · have := MirrorNd.tpairs_lt H μ (H + k) (mem_ends2 (t, H + k) _ hq)
      exact this
    · rw [eμ]; exact upper_t H (H + k) (Nat.le_add_right H k)
  | inr hS =>
    obtain ⟨hμ0, h0, htH⟩ := hS
    obtain ⟨k, ek⟩ := LibNatSub.le_ex htH
    have e : t + (H + k + 1) = 2 * H := by rw [ek]; lib_nat
    have hsp : tpairs H μ = sp H := by unfold tpairs; rw [SMatLook.beq_f hμ0]; rfl
    have hq : (t, H + k + 1) ∈ tpairs H μ := by rw [hsp]; exact sp_complete H t (H + k + 1) h0 htH e
    refine ⟨H + k + 1, ?_, upper_s H _ μ hμ0 (Nat.lt_succ_of_le (Nat.le_add_right H k)),
      tau_pair H _ _ (mirror_mem H t (H + k + 1) c1 c2 c3 μ h1 h2 h3 hμ hq)⟩
    exact MirrorNd.tpairs_lt H μ (H + k + 1) (mem_ends2 (t, H + k + 1) _ hq)

/-- **sθ sends the variables of a lower link to polynomials of the upper links** -/
theorem move_lower (N H : Nat) (hB : 0 < 2 * N * N) (v : Nat)
    (hv : blkOK (2 * N * N) (sideL (SideRules.sL H) H) v = true) :
    depOnN (nLinks H) (sideL (sR H) H) (evC N (sθ N (mirrorPairs H) (bsT H) v)) := by
  have hS : (sideL (sR H) H).length = nLinks H := by rw [len_side, nLinks_eq]
  obtain ⟨d, r, hr, e⟩ := dec_ex (2 * N * N) hB v
  rw [e] at hv ⊢
  have hvars := sθ_vars N (mirrorPairs H) (bsT H) (ps_ne H) d r hr
  refine dep_vars N _ _ hS _ (fun t ht u hu => ?_)
  obtain ⟨r', hr', eu⟩ := hvars t ht u hu
  rw [eu]
  cases blk_dec _ _ d r hr hv with
  | inl hl =>
    rw [len_side] at hl
    rw [tau_fix H d (not_end_ge H d hl)]
    exact blk_beyond _ _ d r' hr' (by rw [len_side]; exact hl)
  | inr hn =>
    have hd := nth_lt _ d hn
    rw [len_side] at hd
    obtain ⟨t, c1, c2, c3, μ, ht, h1, h2, h3, hμ, ed⟩ := idx_ex H d hd
    rw [ed] at hn ⊢
    rw [nth_sideL _ H t c1 c2 c3 μ ht h1 h2 h3 hμ] at hn
    obtain ⟨b, hb, hR, eb⟩ := lower_mirror H t c1 c2 c3 μ ht h1 h2 h3 hμ hn
    rw [eb]
    refine blkOK_of_nth _ _ _ r' hr' ?_
    rw [nth_sideL _ H b c1 c2 c3 μ hb h1 h2 h3 hμ]
    exact hR

/-! ## reflection positivity -/

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **reflection positivity of the torus time reflection on polynomials** -/
theorem lat_rp (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (H : Nat) (hB : 0 < 2 * G.N * G.N) (F : MP)
    (hvars : ∀ t, t ∈ F → ∀ v, v ∈ t.2 → blkOK (2 * G.N * G.N) (sideL (sP H) H) v = true ∨
      blkOK (2 * G.N * G.N) (sideL (SideRules.sL H) H) v = true) :
    ratO.le ratR.zero (integN G h (nLinks H) (mpMul F (subst (sθ G.N (mirrorPairs H) (bsT H)) F))) := by
  have hl : ∀ s, (sideL s H).length = nLinks H := fun s => by rw [len_side, nLinks_eq]
  refine RPPoly.rp_subst G h hh (nLinks H) _ ?_ _ _ _ _ (hl _) (hl _) (hl _) (hl _) (dPLR H) (dLR H) (cL H) (cR H)
    (fix_plane G.N H hB) (move_lower G.N H hB) F hvars
  exact integN_sθ G h hh hgrp hOX (nLinks H) _ (fun p hp => by
      have := pairs_ok H p hp
      rw [nLinks_eq]; exact ⟨this.1, this.2⟩) _
    (fun b hb => by rw [nLinks_eq]; exact bsT_lt H b hb)

end

end LatSides

#print axioms LatSides.quot_lt
#print axioms LatSides.nLinks_eq
#print axioms LatSides.len_side
#print axioms LatSides.two_pos
#print axioms LatSides.idx_ex
#print axioms LatSides.idx_lt
#print axioms LatSides.nth_lt
#print axioms LatSides.blk_dec
#print axioms LatSides.blk_beyond
#print axioms LatSides.ends_lt
#print axioms LatSides.bsT_lt
#print axioms LatSides.not_end_ge
#print axioms LatSides.tau_fix
#print axioms LatSides.plane_rule
#print axioms LatSides.fix_plane
#print axioms LatSides.lower_rule
#print axioms LatSides.upper_t
#print axioms LatSides.upper_s
#print axioms LatSides.lower_mirror
#print axioms LatSides.move_lower
#print axioms LatSides.lat_rp
