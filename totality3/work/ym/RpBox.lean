/-
  ym/RpBox — T45, CL1-a4, step 1 on the box: the reflection x_0 → −x_0 of the box 2^(j+1) × 2^(j+1) × 2^(j+1) × 2^(j+2) of ym/TwistBox
  satisfies the conditions Mir of ym/RpPair.  The planes x_0 = 0 and x_0 = 2^j are fixed; the links in direction 0 at x_0 go to the
  links at −x_0 − 1 and are conjugated, the other links at x_0 go to −x_0.
    re, ne      x ↦ s − 1 − x and x ↦ −x mod s, with their rules
    dec         every link number below nL k is idx k z μ
    σb          the map of the link numbers; σ_idx its value
    mir_box     **the conditions Mir**
  Lean 4 core only, no axioms.
-/
import ym.RpPair
import ym.LinkGauge
import ym.SideRules

namespace RpBox

open LibRat LibRing Open.YangMills Open.YangMillsC TwistBox LinkGauge

/-! ## the circle -/

def re (s x : Nat) : Nat := s - (x + 1)
def ne (s x : Nat) : Nat := inc s (re s x)

theorem re_eq (s x y : Nat) (h : s = x + 1 + y) : re s x = y := by
  unfold re
  rw [h]
  exact LibNatSub.add_sub_l _ _

theorem ex_y (s x : Nat) (h : x < s) : ∃ y, s = x + 1 + y := LibNatSub.le_ex (show x + 1 ≤ s from h)

theorem re_lt (s x : Nat) (h : x < s) : re s x < s := by
  obtain ⟨y, e⟩ := ex_y s x h
  rw [re_eq s x y e, e, show x + 1 + y = y + 1 + x by lib_nat]
  exact Nat.le_add_right (y + 1) x

theorem re_re (s x : Nat) (h : x < s) : re s (re s x) = x := by
  obtain ⟨y, e⟩ := ex_y s x h
  rw [re_eq s x y e]
  exact re_eq s y x (by rw [e]; lib_nat)

theorem ne_lt (s x : Nat) (h : x < s) : ne s x < s := inc_lt _ _ (re_lt s x h)

theorem ne_zero (s : Nat) (h : 0 < s) : ne s 0 = 0 := by
  obtain ⟨y, e⟩ := ex_y s 0 h
  unfold ne inc
  rw [re_eq s 0 y e]
  exact ite_eq_left (by rw [e]; lib_nat)

theorem ne_eq (s a b : Nat) (h : s = a + 1 + (b + 1)) : ne s (a + 1) = b + 1 := by
  unfold ne inc
  rw [re_eq s (a + 1) b (by rw [h]; lib_nat)]
  exact ite_eq_right (fun e => by
    have q : b + 1 < s := by
      rw [h, show a + 1 + (b + 1) = b + 1 + 1 + a by lib_nat]
      exact Nat.le_add_right (b + 1 + 1) a
    rw [e] at q
    exact Nat.lt_irrefl s q)

theorem ne_ne (s x : Nat) (h : x < s) : ne s (ne s x) = x := by
  cases x with
  | zero => rw [ne_zero s h, ne_zero s h]
  | succ a =>
    obtain ⟨y, e⟩ := ex_y s (a + 1) h
    have e' : s = a + 1 + (y + 1) := by rw [e]; lib_nat
    rw [ne_eq s a y e']
    exact ne_eq s y a (by rw [e]; lib_nat)

/-- −(x + 1) = (−x) − 1 -/
theorem ne_inc (s x : Nat) (h : x < s) : ne s (inc s x) = re s x := by
  obtain ⟨y, e⟩ := ex_y s x h
  rw [re_eq s x y e]
  cases y with
  | zero =>
    have q : inc s x = 0 := ite_eq_left e.symm
    rw [q]
    exact ne_zero s (Nat.lt_of_le_of_lt (Nat.zero_le x) h)
  | succ b =>
    have q : inc s x = x + 1 := ite_eq_right (fun g => by
      have t : x + 1 < x + 1 + (b + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos b)
      rw [← e, g] at t
      exact Nat.lt_irrefl s t)
    rw [q]
    exact ne_eq s x b e

theorem ne_half (m : Nat) (h : 0 < m) : ne (m + m) m = m := by
  cases m with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ a => exact ne_eq _ a a rfl

theorem re_low (m x : Nat) (h : x < m) : m ≤ re (m + m) x := by
  obtain ⟨q, e⟩ := ex_y m x h
  rw [re_eq (m + m) x (q + m) (by
    have t : x + 1 + (q + m) = (x + 1 + q) + m := by lib_nat
    rw [t, ← e])]
  exact Nat.le_add_left m q

theorem ne_low (m x : Nat) (h0 : x ≠ 0) (h : x < m) : m < ne (m + m) x := by
  cases x with
  | zero => exact absurd rfl h0
  | succ a =>
    obtain ⟨q, e⟩ := ex_y m (a + 1) h
    rw [ne_eq (m + m) a (q + m) (by
      have t : a + 1 + (q + m + 1) = (a + 1 + 1 + q) + m := by lib_nat
      rw [t, ← e])]
    exact Nat.lt_succ_of_le (Nat.le_add_left m q)

/-! ## the link numbers -/

theorem p2 (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => exact Nat.succ_pos 0
  | succ k ih => exact Nat.mul_lt_mul_of_pos_right ih (Nat.succ_pos 1)

/-- **every link number below nL k comes from a link of the box** -/
theorem dec (k c : Nat) (h : c < nL k) : ∃ z μ, InB k z ∧ μ < 4 ∧ c = idx k z μ := by
  obtain ⟨a, μ, hμ, e⟩ := VarDec.dm_ex 4 (Nat.succ_pos 3) c
  obtain ⟨b, z3, h3, e3⟩ := VarDec.dm_ex (2 ^ (k + 1)) (p2 (k + 1)) a
  obtain ⟨d, z2, h2, e2⟩ := VarDec.dm_ex (2 ^ k) (p2 k) b
  obtain ⟨z0, z1, h1, e1⟩ := VarDec.dm_ex (2 ^ k) (p2 k) d
  have ec : c = idx k (z0, z1, z2, z3) μ := by
    rw [e, e3, e2, e1]
    rfl
  refine ⟨(z0, z1, z2, z3), μ, ⟨?_, h1, h2, h3⟩, hμ, ec⟩
  cases Nat.lt_or_ge z0 (2 ^ k) with
  | inl g => exact g
  | inr g =>
    have a1 := Nat.le_trans (Nat.mul_le_mul g (Nat.le_refl (2 ^ k))) (Nat.le_add_right _ z1)
    have a2 := Nat.le_trans (Nat.mul_le_mul a1 (Nat.le_refl (2 ^ k))) (Nat.le_add_right _ z2)
    have a3 := Nat.le_trans (Nat.mul_le_mul a2 (Nat.le_refl (2 ^ (k + 1)))) (Nat.le_add_right _ z3)
    have a4 : nL k ≤ idx k (z0, z1, z2, z3) μ := Nat.le_trans (Nat.mul_le_mul a3 (Nat.le_refl 4)) (Nat.le_add_right _ μ)
    rw [← ec] at a4
    exact absurd (Nat.lt_of_lt_of_le h a4) (Nat.lt_irrefl c)

/-- the reflected coordinate for a link in direction μ -/
def rc (s μ x : Nat) : Nat := cond (Nat.beq μ 0) (re s x) (ne s x)

theorem rc_lt (s μ x : Nat) (h : x < s) : rc s μ x < s := by
  unfold rc
  cases Nat.beq μ 0 with
  | true => exact re_lt s x h
  | false => exact ne_lt s x h

theorem rc_rc (s μ x : Nat) (h : x < s) : rc s μ (rc s μ x) = x := by
  unfold rc
  cases Nat.beq μ 0 with
  | true => exact re_re s x h
  | false => exact ne_ne s x h

def rz (k μ : Nat) (z : St) : St := (rc (2 ^ k) μ z.1, z.2)

theorem rz_in (k μ : Nat) (z : St) (h : InB k z) : InB k (rz k μ z) := ⟨rc_lt _ μ _ h.1, h.2⟩

/-- the reflection on link numbers -/
def σb (k c : Nat) : Nat := if c < nL k then idx k (rz k (dc k c).2 (dc k c).1) (dc k c).2 else c

theorem σ_idx (k : Nat) (z : St) (μ : Nat) (h : InB k z) (hμ : μ < 4) : σb k (idx k z μ) = idx k (rz k μ z) μ := by
  unfold σb
  rw [ite_eq_left (idx_lt k z μ h hμ), dc_idx k z μ h hμ]

/-- the links in direction 0 are conjugated -/
def stb (k c : Nat) : Bool := Nat.beq (dc k c).2 0

theorem st_idx (k : Nat) (z : St) (μ : Nat) (h : InB k z) (hμ : μ < 4) : stb k (idx k z μ) = Nat.beq μ 0 := by
  unfold stb
  rw [dc_idx k z μ h hμ]

/-- a rule on (x_0, direction) as a mark of the links of the box -/
def mk (k : Nat) (f : Nat → Nat → Bool) (c : Nat) : Bool := Nat.blt c (nL k) && f (dc k c).1.1 (dc k c).2

theorem mk_idx (k : Nat) (f : Nat → Nat → Bool) (z : St) (μ : Nat) (h : InB k z) (hμ : μ < 4) : mk k f (idx k z μ) = f z.1 μ := by
  unfold mk
  rw [dc_idx k z μ h hμ, HaarSwap.blt_t (idx_lt k z μ h hμ)]
  rfl

theorem and_t : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

theorem or_t : ∀ a b : Bool, (a || b) = true → a = true ∨ b = true
  | true, _, _ => Or.inl rfl
  | false, _, h => Or.inr h

theorem not_t : ∀ a : Bool, (!a) = true → a = false
  | true, h => Bool.noConfusion h
  | false, _ => rfl

theorem mk_lt (k : Nat) (f : Nat → Nat → Bool) (c : Nat) (h : mk k f c = true) : c < nL k := WSplit.lt_of_blt (and_t _ _ h).1

/-- **the reflection of the box satisfies the conditions of ym/RpPair** -/
theorem mir_box (j : Nat) : RpPair.Mir (nL (j + 1)) (σb (j + 1)) (stb (j + 1)) (mk (j + 1) (SideRules.sP (2 ^ j)))
    (mk (j + 1) (SideRules.sL (2 ^ j))) (mk (j + 1) (SideRules.sR (2 ^ j))) := by
  have hs : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
    show 2 ^ j * 2 = _
    lib_nat
  have out : ∀ c, nL (j + 1) ≤ c → σb (j + 1) c = c := fun c h => ite_eq_right (Nat.not_lt_of_le h)
  refine ⟨fun c => ?_, fun c h => ?_, out, fun c h => ?_, fun c h => ?_, fun c h => ?_, fun c h => ?_⟩
  · cases Nat.lt_or_ge c (nL (j + 1)) with
    | inl g =>
      obtain ⟨z, μ, hz, hμ, e⟩ := dec _ c g
      rw [e, σ_idx _ z μ hz hμ, σ_idx _ _ μ (rz_in _ μ z hz) hμ]
      show idx (j + 1) (rc _ μ (rc _ μ z.1), z.2) μ = _
      rw [rc_rc _ μ _ hz.1]
    | inr g => rw [out c g, out c g]
  · obtain ⟨z, μ, hz, hμ, e⟩ := dec _ c h
    rw [e, σ_idx _ z μ hz hμ]
    exact idx_lt _ _ μ (rz_in _ μ z hz) hμ
  · obtain ⟨z, μ, hz, hμ, e⟩ := dec _ c (mk_lt _ _ c h)
    rw [e, mk_idx _ _ z μ hz hμ] at h
    obtain ⟨h1, h2⟩ := and_t _ _ h
    have b := not_t _ h1
    rw [e, σ_idx _ z μ hz hμ, st_idx _ z μ hz hμ]
    refine ⟨?_, b⟩
    have q : rc (2 ^ (j + 1)) μ z.1 = z.1 := by
      unfold rc
      rw [b]
      show ne (2 ^ (j + 1)) z.1 = z.1
      cases or_t _ _ h2 with
      | inl a => rw [SMatLook.beq_t a]; exact ne_zero _ (p2 _)
      | inr a => rw [SMatLook.beq_t a, hs]; exact ne_half _ (p2 j)
    show idx (j + 1) (rc (2 ^ (j + 1)) μ z.1, z.2) μ = _
    rw [q]
  · obtain ⟨z, μ, hz, hμ, e⟩ := dec _ c (mk_lt _ _ c h)
    rw [e, mk_idx _ _ z μ hz hμ] at h
    rw [e, σ_idx _ z μ hz hμ, mk_idx _ _ _ μ (rz_in _ μ z hz) hμ]
    show SideRules.sR (2 ^ j) (rc (2 ^ (j + 1)) μ z.1) μ = true
    unfold SideRules.sL at h
    unfold SideRules.sR rc
    rw [hs]
    cases b : Nat.beq μ 0 with
    | true =>
      rw [b] at h
      have g : Nat.blt z.1 (2 ^ j) = true := by
        cases or_t _ _ h with
        | inl a => exact a
        | inr a => exact Bool.noConfusion a
      rw [show cond true (re (2 ^ j + 2 ^ j) z.1) (ne (2 ^ j + 2 ^ j) z.1) = re (2 ^ j + 2 ^ j) z.1 from rfl,
        HaarSwap.blt_f (re_low _ _ (WSplit.lt_of_blt g))]
      rfl
    | false =>
      rw [b] at h
      have g : (!(Nat.beq z.1 0) && Nat.blt z.1 (2 ^ j)) = true := h
      obtain ⟨g1, g2⟩ := and_t _ _ g
      have n0 : z.1 ≠ 0 := fun q => by
        have t := not_t _ g1
        rw [q] at t
        exact Bool.noConfusion t
      have u := ne_low (2 ^ j) z.1 n0 (WSplit.lt_of_blt g2)
      rw [show cond false (re (2 ^ j + 2 ^ j) z.1) (ne (2 ^ j + 2 ^ j) z.1) = ne (2 ^ j + 2 ^ j) z.1 from rfl,
        HaarSwap.blt_f (Nat.le_of_lt u), SMatLook.beq_f (fun q => Nat.lt_irrefl (2 ^ j) (by rw [q] at u; exact u))]
      rfl
  · obtain ⟨h1, h2⟩ := h
    refine SideRules.rule_PLR (2 ^ j) (dc (j + 1) c).1.1 (dc (j + 1) c).2 ⟨(and_t _ _ h1).2, ?_⟩
    unfold SideRules.sLR
    cases or_t _ _ h2 with
    | inl a => rw [(and_t _ _ a).2]; rfl
    | inr a =>
      rw [(and_t _ _ a).2]
      cases SideRules.sL (2 ^ j) (dc (j + 1) c).1.1 (dc (j + 1) c).2 <;> rfl
  · exact SideRules.rule_LR (2 ^ j) (dc (j + 1) c).1.1 (dc (j + 1) c).2 ⟨(and_t _ _ h.1).2, (and_t _ _ h.2).2⟩

end RpBox

#print axioms RpBox.ne_ne
#print axioms RpBox.ne_inc
#print axioms RpBox.dec
#print axioms RpBox.σ_idx
#print axioms RpBox.mir_box
