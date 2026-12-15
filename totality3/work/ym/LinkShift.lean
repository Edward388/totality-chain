/-
  ym/LinkShift — T45C-g5 step g5-8 (supports of the family observable, part 3): local observables.  An observable F₀
  whose variables lie on the links (t, c₁, c₂, c₃, μ) of a predicate P (in practice a finite list of links, of a size
  independent of the box, so that the clustering constant of ym/GapWilsonLimG stays uniform) is moved by the time
  translation S to the links of the translated predicate, and by S^k to the links (t + k, c, μ) for (t, c, μ) in P.
    LinkP          the variables of the links of a predicate P
    shP            the links of P translated by k in time
    vars_sS_P      S maps LinkP (shP P k) to LinkP (shP P (k + 1)) (no wrap-around)
    vars_sPow_P    S^k maps LinkP P to LinkP (shP P k)
    mirP, vars_θ_P θ maps LinkP P (links at times 0 < t < H) to LinkP (mirP H P)
  Lean 4 core only, no axioms.
-/
import ym.ThetaShiftP

namespace LinkShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP ThetaDep ThetaEv TorusRefl SwapPair SwapVal
  LatEv TransW ThetaShiftP

/-- a link of the box: (time, c₁, c₂, c₃, direction) -/
abbrev Lnk := Nat × Nat × Nat × Nat × Nat

/-- the variables of the links of a predicate P -/
def LinkP (N H : Nat) (P : Lnk → Prop) (v : Nat) : Prop :=
  ∃ t c1 c2 c3 μ r, P (t, c1, c2, c3, μ) ∧ t < 2 * H ∧ c1 < 2 * H ∧ c2 < 2 * H ∧ c3 < 2 * H ∧ μ < 4 ∧ r < 2 * N * N ∧
    v = idxL H t c1 c2 c3 μ * (2 * N * N) + r

/-- the links of P translated by k in time -/
def shP (P : Lnk → Prop) (k : Nat) (l : Lnk) : Prop := ∃ t, P (t, l.2) ∧ l.1 = t + k

theorem shP_zero (P : Lnk → Prop) (l : Lnk) (h : P l) : shP P 0 l := ⟨l.1, h, rfl⟩

/-- **S maps the links of shP P k to those of shP P (k + 1)** -/
theorem vars_sS_P (N K : Nat) (P : Lnk → Prop) (k : Nat) (v : Nat) (hv : LinkP N (K + 1) (shP P k) v)
    (hT : ∀ t c1 c2 c3 μ, shP P k (t, c1, c2, c3, μ) → t + 1 < 2 * K + 2) :
    VarsIn (LinkP N (K + 1) (shP P (k + 1))) (ZShift.sS N K v) := by
  obtain ⟨t, c1, c2, c3, μ, r, hp, ht, h1, h2, h3, hμ, hr, e⟩ := hv
  have htK : t + 1 < 2 * K + 2 := hT t c1 c2 c3 μ hp
  rw [e]
  show VarsIn _ (subst (sL N []) (mpV (swV (2 * N * N) (TimeShift.cyc (MirrorLink.SL (K + 1)) (2 * K + 1))
    (idxL (K + 1) t c1 c2 c3 μ * (2 * N * N) + r))))
  rw [swV_dec (2 * N * N) r hr _ (cyc_ne K), MirrorLink.shift_link (K + 1) (2 * K + 1) t c1 c2 c3 μ h1 h2 h3 hμ]
  have htK' : t < 2 * K + 1 := Nat.lt_of_succ_lt_succ htK
  rw [ThetaShift.rho_succ _ _ htK']
  obtain ⟨t0, hp0, et⟩ := hp
  refine vars_subst _ _ _ (fun t' ht' v' hv' => ?_)
  cases ht' with
  | head =>
    cases hv' with
    | head =>
      refine vars_mpV _ _ ⟨t + 1, c1, c2, c3, μ, r, ⟨t0, hp0, ?_⟩, ?_, h1, h2, h3, hμ, hr, rfl⟩
      · show t + 1 = t0 + k + 1
        rw [show t = t0 + k from et]
      · exact (show t + 1 < 2 * (K + 1) from htK)
    | tail _ h => nomatch h
  | tail _ h => nomatch h

/-- **S^k maps the links of P to those of shP P k** -/
theorem vars_sPow_P (N K : Nat) (P : Lnk → Prop) (m : Nat) (hP : ∀ l, P l → l.1 ≤ m) :
    ∀ k (F : MP), m + k < 2 * K + 2 → VarsIn (LinkP N (K + 1) (shP P 0)) F →
      VarsIn (LinkP N (K + 1) (shP P k)) (sPow N K k F)
  | 0, _, _, hF => hF
  | k + 1, F, hk, hF => by
    have hk' : m + k + 1 < 2 * K + 2 := hk
    have ih := vars_sPow_P N K P m hP k F (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hk')) hF
    refine vars_subst _ _ _ (fun t ht v hv => vars_sS_P N K P k v (ih t ht v hv) (fun t1 c1 c2 c3 μ hs => ?_))
    obtain ⟨t0, hp0, et⟩ := hs
    have h0 : t0 ≤ m := hP _ hp0
    have e1 : t1 + 1 = t0 + k + 1 := by rw [show t1 = t0 + k from et]
    rw [e1]
    exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.add_le_add_right h0 k)) hk'


/-- the mirror image of a link under θ: a time-like link at t goes to the time-like link at 2H − 1 − t, a space-like
    link at 0 < t < H to the space-like link at 2H − t -/
def mirP (H : Nat) (P : Lnk → Prop) (l : Lnk) : Prop :=
  ∃ t, P (t, l.2) ∧ ((l.2.2.2.2 = 0 ∧ t + l.1 + 1 = 2 * H) ∨ (l.2.2.2.2 ≠ 0 ∧ t + l.1 = 2 * H))

theorem comp_lt {t n : Nat} (h : t < n) : ∃ k, t + k + 1 = n := by
  obtain ⟨k, e⟩ := LibNatSub.le_ex h
  exact ⟨k, ((show t + k + 1 = t + 1 + k by lib_nat).trans e.symm)⟩

/-- **θ maps the links of P (at times 0 < t < H) to those of mirP H P** -/
theorem vars_θ_P (N H : Nat) (P : Lnk → Prop) (hP : ∀ l, P l → 0 < l.1 ∧ l.1 < H) (v : Nat)
    (hv : LinkP N H P v) : VarsIn (LinkP N H (mirP H P)) (LatLim.sθL N H v) := by
  obtain ⟨t, c1, c2, c3, μ, r, hp, _, h1, h2, h3, hμ, hr, e⟩ := hv
  rw [e]
  have hv' := sθ_vars N (mirrorPairs H) (MirrorBs.bsT H) (ps_ne H) (idxL H t c1 c2 c3 μ) r hr
  have hb := hP _ hp
  have h0t : 0 < t := hb.1
  have htH : t < H := hb.2
  have hH2 : H ≤ 2 * H := Nat.le.intro (show H + H = 2 * H by lib_nat)
  have ht2 : t < 2 * H := Nat.lt_of_lt_of_le htH hH2
  obtain ⟨k0, ek0⟩ := comp_lt ht2
  have hk : ∃ k, tauL (mirrorPairs H) (idxL H t c1 c2 c3 μ) = idxL H k c1 c2 c3 μ ∧ mirP H P (k, c1, c2, c3, μ) ∧
      k < 2 * H := by
    cases Nat.decEq μ 0 with
    | isTrue e0 =>
      subst e0
      refine ⟨k0, tau_pair H _ _ (MirrorMem.mirror_mem H t k0 c1 c2 c3 0 h1 h2 h3 MirrorBs.four_pos
        (MirrorMem.tpairs_time H t k0 htH ek0)), ⟨t, hp, Or.inl ⟨rfl, ek0⟩⟩, ?_⟩
      exact Nat.le.intro ((show k0 + 1 + t = t + k0 + 1 by lib_nat).trans ek0)
    | isFalse n0 =>
      have hμb : Nat.beq μ 0 = false := by
        cases eb : Nat.beq μ 0 with
        | false => rfl
        | true => exact absurd (SMatLook.beq_t eb) n0
      have ek : t + (k0 + 1) = 2 * H := (show t + (k0 + 1) = t + k0 + 1 by lib_nat).trans ek0
      refine ⟨k0 + 1, tau_pair H _ _ (MirrorMem.mirror_mem H t (k0 + 1) c1 c2 c3 μ h1 h2 h3 hμ
        (MirrorMem.tpairs_space H t (k0 + 1) μ hμb h0t htH ek)), ⟨t, hp, Or.inr ⟨n0, ek⟩⟩, ?_⟩
      have e3 : k0 + 1 + 1 ≤ t + (k0 + 1) := by
        rw [Nat.add_comm t]
        exact Nat.add_le_add_left h0t (k0 + 1)
      exact Nat.le_trans e3 (Nat.le_of_eq ek)
  obtain ⟨k, ek, hm, hk2⟩ := hk
  rw [ek] at hv'
  intro t' ht' u hu
  obtain ⟨r', hr', eu⟩ := hv' t' ht' u hu
  exact ⟨k, c1, c2, c3, μ, r', hm, hk2, h1, h2, h3, hμ, hr', eu⟩

end LinkShift

#print axioms LinkShift.shP_zero
#print axioms LinkShift.vars_sS_P
#print axioms LinkShift.vars_sPow_P
#print axioms LinkShift.vars_θ_P
