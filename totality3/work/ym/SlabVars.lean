/-
  ym/SlabVars — T45C-g5 step g5-8 (supports of the family observable): the variables of the links whose time lies in
  a slab lo ≤ t ≤ hi of the box H = K + 1, and the time translation S (ym/ZShift.sS) moves the slab [lo, hi] to
  [lo + 1, hi + 1] (no wrap-around while hi + 1 < 2H).  So the translate S^k F₀ of an observable F₀ of the slab [0, w]
  lives in the slab [k, k + w], which is what the clustering of two members of the family needs (two far slabs,
  ym/SlabSepW).
    SlabV          the variables of the links at times lo … hi
    slab_low       SlabV lo hi ⊆ ThetaShiftP.LowV hi
    vars_sS2       S maps SlabV lo hi to SlabV (lo + 1) (hi + 1)
    vars_sPow2     S^k maps SlabV lo hi to SlabV (lo + k) (hi + k)
    vars_θ         θ maps SlabV lo hi (0 < lo, hi < H) into SlabV lo′ hi′ (lo′ + hi + 1 = 2H, hi′ + lo = 2H)
  Lean 4 core only, no axioms.
-/
import ym.ThetaShiftP
import ym.SlabSepW

namespace SlabVars

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP ThetaDep ThetaEv TorusRefl SwapPair SwapVal
  LatEv TransW ThetaShiftP

/-- the variables of the links at times lo … hi -/
def SlabV (N H lo hi : Nat) (v : Nat) : Prop :=
  ∃ t c1 c2 c3 μ r, lo ≤ t ∧ t ≤ hi ∧ c1 < 2 * H ∧ c2 < 2 * H ∧ c3 < 2 * H ∧ μ < 4 ∧ r < 2 * N * N ∧
    v = idxL H t c1 c2 c3 μ * (2 * N * N) + r

theorem slab_low (N H lo hi v : Nat) (hv : SlabV N H lo hi v) : LowV N H hi v := by
  obtain ⟨t, c1, c2, c3, μ, r, _, ht, h1, h2, h3, hμ, hr, e⟩ := hv
  exact ⟨t, c1, c2, c3, μ, r, ht, h1, h2, h3, hμ, hr, e⟩

/-- **S maps the slab [lo, hi] to [lo + 1, hi + 1]** -/
theorem vars_sS2 (N K lo hi : Nat) (hm : hi + 1 < 2 * K + 2) (v : Nat) (hv : SlabV N (K + 1) lo hi v) :
    VarsIn (SlabV N (K + 1) (lo + 1) (hi + 1)) (ZShift.sS N K v) := by
  obtain ⟨t, c1, c2, c3, μ, r, hl, ht, h1, h2, h3, hμ, hr, e⟩ := hv
  rw [e]
  show VarsIn _ (subst (sL N []) (mpV (swV (2 * N * N) (TimeShift.cyc (MirrorLink.SL (K + 1)) (2 * K + 1))
    (idxL (K + 1) t c1 c2 c3 μ * (2 * N * N) + r))))
  rw [swV_dec (2 * N * N) r hr _ (cyc_ne K), MirrorLink.shift_link (K + 1) (2 * K + 1) t c1 c2 c3 μ h1 h2 h3 hμ]
  have htK : t < 2 * K + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ht)
    (Nat.le_of_lt_succ (show hi + 1 < 2 * K + 1 + 1 from hm))
  rw [ThetaShift.rho_succ _ _ htK]
  refine vars_subst _ _ _ (fun t' ht' v' hv' => ?_)
  cases ht' with
  | head =>
    cases hv' with
    | head => exact vars_mpV _ _ ⟨t + 1, c1, c2, c3, μ, r, Nat.succ_le_succ hl, Nat.succ_le_succ ht, h1, h2, h3, hμ, hr, rfl⟩
    | tail _ h => nomatch h
  | tail _ h => nomatch h

/-- **S^k maps the slab [lo, hi] to [lo + k, hi + k]** -/
theorem vars_sPow2 (N K : Nat) : ∀ k lo hi (F : MP), hi + k < 2 * K + 2 → VarsIn (SlabV N (K + 1) lo hi) F →
    VarsIn (SlabV N (K + 1) (lo + k) (hi + k)) (sPow N K k F)
  | 0, _, _, _, _, hF => hF
  | k + 1, lo, hi, F, hk, hF => by
    have hk' : hi + k + 1 < 2 * K + 2 := hk
    have ih := vars_sPow2 N K k lo hi F (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hk')) hF
    exact vars_subst _ _ _ (fun t ht v hv => vars_sS2 N K (lo + k) (hi + k) hk' v (ih t ht v hv))


/-- a + c = b + d, d ≤ c ⇒ a ≤ b -/
theorem le_of_eq_add {a b c d : Nat} (e : a + c = b + d) (h : d ≤ c) : a ≤ b := by
  have k : a + c ≤ b + c := by rw [e]; exact Nat.add_le_add_left h b
  exact SlabSepW.le_cancel c k

theorem comp_lt {t n : Nat} (h : t < n) : ∃ k, t + k + 1 = n := by
  obtain ⟨k, e⟩ := LibNatSub.le_ex h
  exact ⟨k, ((show t + k + 1 = t + 1 + k by lib_nat).trans e.symm)⟩

/-- **θ maps the slab [lo, hi] (0 < lo, hi < H) into [lo′, hi′], lo′ + hi + 1 = 2H, hi′ + lo = 2H** -/
theorem vars_θ (N H lo hi lo' hi' : Nat) (h0 : 0 < lo) (hH : hi < H) (e1 : lo' + hi + 1 = 2 * H)
    (e2 : hi' + lo = 2 * H) (v : Nat) (hv : SlabV N H lo hi v) : VarsIn (SlabV N H lo' hi') (LatLim.sθL N H v) := by
  obtain ⟨t, c1, c2, c3, μ, r, hl, ht, h1, h2, h3, hμ, hr, e⟩ := hv
  rw [e]
  have hv' := sθ_vars N (mirrorPairs H) (MirrorBs.bsT H) (ps_ne H) (idxL H t c1 c2 c3 μ) r hr
  have htH : t < H := Nat.lt_of_le_of_lt ht hH
  have h0t : 0 < t := Nat.lt_of_lt_of_le h0 hl
  have hH2 : H ≤ 2 * H := Nat.le.intro (show H + H = 2 * H by lib_nat)
  have ht2 : t < 2 * H := Nat.lt_of_lt_of_le htH hH2
  obtain ⟨k0, ek0⟩ := comp_lt ht2
  have hk : ∃ k, tauL (mirrorPairs H) (idxL H t c1 c2 c3 μ) = idxL H k c1 c2 c3 μ ∧ lo' ≤ k ∧ k ≤ hi' := by
    cases Nat.decEq μ 0 with
    | isTrue e0 =>
      subst e0
      refine ⟨k0, tau_pair H _ _ (MirrorMem.mirror_mem H t k0 c1 c2 c3 0 h1 h2 h3 MirrorBs.four_pos
        (MirrorMem.tpairs_time H t k0 htH ek0)), ?_, ?_⟩
      · exact le_of_eq_add (c := hi + 1) (d := t + 1)
          ((show lo' + (hi + 1) = lo' + hi + 1 by lib_nat).trans (e1.trans (ek0.symm.trans
            (show t + k0 + 1 = k0 + (t + 1) by lib_nat)))) (Nat.succ_le_succ ht)
      · exact le_of_eq_add (c := t + 1) (d := lo)
          ((show k0 + (t + 1) = t + k0 + 1 by lib_nat).trans (ek0.trans e2.symm))
          (Nat.le_trans hl (Nat.le_succ t))
    | isFalse n0 =>
      have hμb : Nat.beq μ 0 = false := by
        cases eb : Nat.beq μ 0 with
        | false => rfl
        | true => exact absurd (SMatLook.beq_t eb) n0
      have ek : t + (k0 + 1) = 2 * H := (show t + (k0 + 1) = t + k0 + 1 by lib_nat).trans ek0
      refine ⟨k0 + 1, tau_pair H _ _ (MirrorMem.mirror_mem H t (k0 + 1) c1 c2 c3 μ h1 h2 h3 hμ
        (MirrorMem.tpairs_space H t (k0 + 1) μ hμb h0t htH ek)), ?_, ?_⟩
      · exact le_of_eq_add (c := hi + 1) (d := t)
          ((show lo' + (hi + 1) = lo' + hi + 1 by lib_nat).trans (e1.trans (ek.symm.trans
            (show t + (k0 + 1) = k0 + 1 + t by lib_nat)))) (Nat.le_trans ht (Nat.le_succ hi))
      · exact le_of_eq_add (c := t) (d := lo)
          ((show k0 + 1 + t = t + (k0 + 1) by lib_nat).trans (ek.trans e2.symm)) hl
  obtain ⟨k, ek, hkl, hkh⟩ := hk
  rw [ek] at hv'
  intro t' ht' u hu
  obtain ⟨r', hr', eu⟩ := hv' t' ht' u hu
  exact ⟨k, c1, c2, c3, μ, r', hkl, hkh, h1, h2, h3, hμ, hr', eu⟩

end SlabVars

#print axioms SlabVars.slab_low
#print axioms SlabVars.vars_sS2
#print axioms SlabVars.vars_sPow2
#print axioms SlabVars.le_of_eq_add
#print axioms SlabVars.vars_θ
