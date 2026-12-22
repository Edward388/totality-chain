/-
  lib/acc/AccSubbot.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 165 (Shrink, sub-step Sh3):
  Subbotovskaya's one-variable restriction for De Morgan formulas. BF is a binary AND/OR formula over literals; rs i c
  fixes x_i = c and simplifies constants (andR, orR). If the formula is normal for x_i (no sibling of an x_i-leaf
  contains x_i), then the two restrictions together lose at least three leaves per x_i-leaf:
  lv(F|x_i=0) + lv(F|x_i=1) + 3·ℓ_i ≤ 2·lv F (+1 for a lone literal) (subbot), so one value c gives
  2·lv(F|x_i=c) + 3·ℓ_i ≤ 2·lv F (subbot_one) — the shrinkage exponent 3/2 for AND/OR formulas, against the exponent 1
  with MOD gates (AccShrinkPar, wall W29). Restriction is sound (ev_rs).
    BF, ev, lv, li, isLit, Normal, andR, orR, rs, lvR, evR, lv_pos, rs_free, lvR_andR, lvR_orR, ev_andR, ev_orR,
    ev_rs, eL, lit_cases, rs_lit, litv, andL, andRt, orL, orRt, arL, arR, subbot, subbot_one
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDeg3Ramsey

namespace LibAccSubbot
open LibAccBitSearch

inductive BF where
  | lit : Nat → Bool → BF
  | and : BF → BF → BF
  | or : BF → BF → BF

def ev (x : Nat → Bool) : BF → Bool
  | .lit j b => match b with | true => x j | false => !x j
  | .and f g => ev x f && ev x g
  | .or f g => ev x f || ev x g

def lv : BF → Nat
  | .lit _ _ => 1
  | .and f g => lv f + lv g
  | .or f g => lv f + lv g

/-- number of x_i-leaves. -/
def li (i : Nat) : BF → Nat
  | .lit j _ => match Nat.beq j i with | true => 1 | false => 0
  | .and f g => li i f + li i g
  | .or f g => li i f + li i g

def isLit (i : Nat) : BF → Bool
  | .lit j _ => Nat.beq j i
  | .and _ _ => false
  | .or _ _ => false

/-- no sibling of an x_i-leaf contains x_i. -/
def Normal (i : Nat) : BF → Prop
  | .lit _ _ => True
  | .and f g => Normal i f ∧ Normal i g ∧ (isLit i f = true → li i g = 0) ∧ (isLit i g = true → li i f = 0)
  | .or f g => Normal i f ∧ Normal i g ∧ (isLit i f = true → li i g = 0) ∧ (isLit i g = true → li i f = 0)

def andR (r s : Sum Bool BF) : Sum Bool BF :=
  match r with
  | .inl false => .inl false
  | .inl true => s
  | .inr f => match s with
    | .inl false => .inl false
    | .inl true => .inr f
    | .inr g => .inr (.and f g)

def orR (r s : Sum Bool BF) : Sum Bool BF :=
  match r with
  | .inl true => .inl true
  | .inl false => s
  | .inr f => match s with
    | .inl true => .inl true
    | .inl false => .inr f
    | .inr g => .inr (.or f g)

/-- fix x_i = c and simplify. -/
def rs (i : Nat) (c : Bool) : BF → Sum Bool BF
  | .lit j b => match Nat.beq j i with
    | true => .inl (match b with | true => c | false => !c)
    | false => .inr (.lit j b)
  | .and f g => andR (rs i c f) (rs i c g)
  | .or f g => orR (rs i c f) (rs i c g)

def lvR : Sum Bool BF → Nat
  | .inl _ => 0
  | .inr f => lv f

def evR (x : Nat → Bool) : Sum Bool BF → Bool
  | .inl b => b
  | .inr f => ev x f

theorem lv_pos : ∀ f : BF, 1 ≤ lv f
  | .lit _ _ => Nat.le_refl 1
  | .and f _ => Nat.le_trans (lv_pos f) (Nat.le_add_right _ _)
  | .or f _ => Nat.le_trans (lv_pos f) (Nat.le_add_right _ _)

theorem rs_free (i : Nat) (c : Bool) : ∀ f : BF, li i f = 0 → rs i c f = .inr f
  | .lit j b, h => by
    revert h
    show (match Nat.beq j i with | true => 1 | false => 0) = 0 → (match Nat.beq j i with
      | true => Sum.inl (match b with | true => c | false => !c) | false => Sum.inr (BF.lit j b)) = _
    match Nat.beq j i with
    | true => exact fun h => Nat.noConfusion h
    | false => exact fun _ => rfl
  | .and f g, h => by
    have hf : li i f = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h))
    have hg : li i g = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h))
    show andR (rs i c f) (rs i c g) = _
    rw [rs_free i c f hf, rs_free i c g hg]
    rfl
  | .or f g, h => by
    have hf : li i f = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h))
    have hg : li i g = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h))
    show orR (rs i c f) (rs i c g) = _
    rw [rs_free i c f hf, rs_free i c g hg]
    rfl

theorem lvR_andR (r s : Sum Bool BF) : lvR (andR r s) ≤ lvR r + lvR s := by
  match r, s with
  | .inl false, _ => exact Nat.zero_le _
  | .inl true, s => exact Nat.le_of_eq (Nat.zero_add _).symm
  | .inr _, .inl false => exact Nat.zero_le _
  | .inr _, .inl true => exact Nat.le_refl _
  | .inr _, .inr _ => exact Nat.le_refl _

theorem lvR_orR (r s : Sum Bool BF) : lvR (orR r s) ≤ lvR r + lvR s := by
  match r, s with
  | .inl true, _ => exact Nat.zero_le _
  | .inl false, s => exact Nat.le_of_eq (Nat.zero_add _).symm
  | .inr _, .inl true => exact Nat.zero_le _
  | .inr _, .inl false => exact Nat.le_refl _
  | .inr _, .inr _ => exact Nat.le_refl _

theorem ev_andR (x : Nat → Bool) (r s : Sum Bool BF) : evR x (andR r s) = (evR x r && evR x s) := by
  match r, s with
  | .inl false, _ => rfl
  | .inl true, s => exact (Bool.true_and _).symm
  | .inr _, .inl false => exact (Bool.and_false _).symm
  | .inr _, .inl true => exact (Bool.and_true _).symm
  | .inr _, .inr _ => rfl

theorem ev_orR (x : Nat → Bool) (r s : Sum Bool BF) : evR x (orR r s) = (evR x r || evR x s) := by
  match r, s with
  | .inl true, _ => rfl
  | .inl false, s => exact (Bool.false_or _).symm
  | .inr _, .inl true => exact (Bool.or_true _).symm
  | .inr _, .inl false => exact (Bool.or_false _).symm
  | .inr _, .inr _ => rfl

/-- **Restriction is sound.** -/
theorem ev_rs (i : Nat) (c : Bool) (x : Nat → Bool) : ∀ f : BF, evR x (rs i c f) = ev (st x i c) f
  | .lit j b => by
    show evR x (match Nat.beq j i with
      | true => Sum.inl (match b with | true => c | false => !c) | false => Sum.inr (BF.lit j b)) =
      (match b with | true => st x i c j | false => !st x i c j)
    match h : Nat.beq j i with
    | true =>
      have e : j = i := LibMod.beq_true h
      rw [e, st_self]
      rfl
    | false =>
      have e : st x i c j = x j := by
        show (match Nat.beq j i with | true => c | false => x j) = x j
        rw [h]
      rw [e]
      rfl
  | .and f g => by
    show evR x (andR (rs i c f) (rs i c g)) = (ev (st x i c) f && ev (st x i c) g)
    rw [ev_andR, ev_rs i c x f, ev_rs i c x g]
  | .or f g => by
    show evR x (orR (rs i c f) (rs i c g)) = (ev (st x i c) f || ev (st x i c) g)
    rw [ev_orR, ev_rs i c x f, ev_rs i c x g]

def eL (i : Nat) (f : BF) : Nat := match isLit i f with | true => 1 | false => 0

theorem lit_cases (i : Nat) (f : BF) (h : isLit i f = true) : ∃ b, f = .lit i b ∧ li i f = 1 := by
  match f, h with
  | .lit j b, h =>
    have e : j = i := LibMod.beq_true h
    rw [e]
    refine ⟨b, rfl, ?_⟩
    show (match Nat.beq i i with | true => 1 | false => 0) = 1
    rw [LibAccModFlip.beq_self]

theorem rs_lit (i : Nat) (b c : Bool) : rs i c (.lit i b) = .inl (match b with | true => c | false => !c) := by
  show (match Nat.beq i i with
    | true => Sum.inl (match b with | true => c | false => !c) | false => Sum.inr (BF.lit i b)) = _
  rw [LibAccModFlip.beq_self]

theorem litv (b : Bool) : (match b with | true => true | false => !true) =
    !(match b with | true => false | false => !false) := by
  cases b <;> rfl

theorem andL (v : Bool) (g : BF) : lvR (andR (.inl v) (.inr g)) + lvR (andR (.inl (!v)) (.inr g)) = lv g := by
  cases v
  · exact Nat.zero_add _
  · rfl

theorem andRt (v : Bool) (f : BF) : lvR (andR (.inr f) (.inl v)) + lvR (andR (.inr f) (.inl (!v))) = lv f := by
  cases v
  · exact Nat.zero_add _
  · rfl

theorem orL (v : Bool) (g : BF) : lvR (orR (.inl v) (.inr g)) + lvR (orR (.inl (!v)) (.inr g)) = lv g := by
  cases v
  · rfl
  · exact Nat.zero_add _

theorem orRt (v : Bool) (f : BF) : lvR (orR (.inr f) (.inl v)) + lvR (orR (.inr f) (.inl (!v))) = lv f := by
  cases v
  · rfl
  · exact Nat.zero_add _

theorem arL (a : Nat) (h : 1 ≤ a) : a + 3 * (1 + 0) ≤ 2 * (1 + a) + 0 := by
  match a, h with
  | a + 1, _ => exact Nat.le_trans (Nat.le_add_right (a + 1 + 3 * (1 + 0)) a) (Nat.le_of_eq (by lib_nat))

theorem arR (a : Nat) (h : 1 ≤ a) : a + 3 * (0 + 1) ≤ 2 * (a + 1) + 0 := by
  match a, h with
  | a + 1, _ => exact Nat.le_trans (Nat.le_add_right (a + 1 + 3 * (0 + 1)) a) (Nat.le_of_eq (by lib_nat))

/-- **Subbotovskaya's count.** -/
theorem subbot (i : Nat) : ∀ f : BF, Normal i f →
    lvR (rs i false f) + lvR (rs i true f) + 3 * li i f ≤ 2 * lv f + eL i f
  | .lit j b, _ => by
    match h : Nat.beq j i with
    | true =>
      have e : j = i := LibMod.beq_true h
      rw [e, rs_lit, rs_lit]
      have h1 : li i (BF.lit i b) = 1 := by
        show (match Nat.beq i i with | true => 1 | false => 0) = 1
        rw [LibAccModFlip.beq_self]
      have h2 : eL i (BF.lit i b) = 1 := by
        show (match Nat.beq i i with | true => 1 | false => 0) = 1
        rw [LibAccModFlip.beq_self]
      rw [h1, h2]
      exact Nat.le_refl 3
    | false =>
      have h1 : li i (BF.lit j b) = 0 := by
        show (match Nat.beq j i with | true => 1 | false => 0) = 0
        rw [h]
      have h2 : eL i (BF.lit j b) = 0 := by
        show (match Nat.beq j i with | true => 1 | false => 0) = 0
        rw [h]
      rw [rs_free i false _ h1, rs_free i true _ h1, h1, h2]
      exact Nat.le_refl 2
  | .and f g, ⟨hf, hg, h1, h2⟩ => by
    show lvR (andR (rs i false f) (rs i false g)) + lvR (andR (rs i true f) (rs i true g)) + 3 * (li i f + li i g) ≤
      2 * (lv f + lv g) + 0
    match hf' : isLit i f, hg' : isLit i g with
    | true, true =>
      obtain ⟨_, eg, hl⟩ := lit_cases i g hg'
      rw [h1 hf'] at hl
      exact Nat.noConfusion hl
    | true, false =>
      obtain ⟨b, ef, hl⟩ := lit_cases i f hf'
      have z0 := h1 hf'
      rw [ef] at hl
      rw [ef, hl, z0, rs_lit, rs_lit, rs_free i false g z0, rs_free i true g z0, litv b, andL]
      exact arL (lv g) (lv_pos g)
    | false, true =>
      obtain ⟨b, eg, hl⟩ := lit_cases i g hg'
      have z0 := h2 hg'
      rw [eg] at hl
      rw [eg, hl, z0, rs_lit, rs_lit, rs_free i false f z0, rs_free i true f z0, litv b, andRt]
      exact arR (lv f) (lv_pos f)
    | false, false =>
      have ihf := subbot i f hf
      have ihg := subbot i g hg
      have ef : eL i f = 0 := by show (match isLit i f with | true => 1 | false => 0) = 0; rw [hf']
      have eg : eL i g = 0 := by show (match isLit i g with | true => 1 | false => 0) = 0; rw [hg']
      rw [ef] at ihf
      rw [eg] at ihg
      have a1 := lvR_andR (rs i false f) (rs i false g)
      have a2 := lvR_andR (rs i true f) (rs i true g)
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add a1 a2) _) (Nat.le_trans (Nat.le_of_eq ?_)
        (Nat.le_trans (Nat.add_le_add ihf ihg) (Nat.le_of_eq ?_)))
      · generalize lvR (rs i false f) = p1
        generalize lvR (rs i false g) = p2
        generalize lvR (rs i true f) = p3
        generalize lvR (rs i true g) = p4
        generalize li i f = l1
        generalize li i g = l2
        lib_nat
      · generalize lv f = p
        generalize lv g = q
        lib_nat
  | .or f g, ⟨hf, hg, h1, h2⟩ => by
    show lvR (orR (rs i false f) (rs i false g)) + lvR (orR (rs i true f) (rs i true g)) + 3 * (li i f + li i g) ≤
      2 * (lv f + lv g) + 0
    match hf' : isLit i f, hg' : isLit i g with
    | true, true =>
      obtain ⟨_, eg, hl⟩ := lit_cases i g hg'
      rw [h1 hf'] at hl
      exact Nat.noConfusion hl
    | true, false =>
      obtain ⟨b, ef, hl⟩ := lit_cases i f hf'
      have z0 := h1 hf'
      rw [ef] at hl
      rw [ef, hl, z0, rs_lit, rs_lit, rs_free i false g z0, rs_free i true g z0, litv b, orL]
      exact arL (lv g) (lv_pos g)
    | false, true =>
      obtain ⟨b, eg, hl⟩ := lit_cases i g hg'
      have z0 := h2 hg'
      rw [eg] at hl
      rw [eg, hl, z0, rs_lit, rs_lit, rs_free i false f z0, rs_free i true f z0, litv b, orRt]
      exact arR (lv f) (lv_pos f)
    | false, false =>
      have ihf := subbot i f hf
      have ihg := subbot i g hg
      have ef : eL i f = 0 := by show (match isLit i f with | true => 1 | false => 0) = 0; rw [hf']
      have eg : eL i g = 0 := by show (match isLit i g with | true => 1 | false => 0) = 0; rw [hg']
      rw [ef] at ihf
      rw [eg] at ihg
      have a1 := lvR_orR (rs i false f) (rs i false g)
      have a2 := lvR_orR (rs i true f) (rs i true g)
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add a1 a2) _) (Nat.le_trans (Nat.le_of_eq ?_)
        (Nat.le_trans (Nat.add_le_add ihf ihg) (Nat.le_of_eq ?_)))
      · generalize lvR (rs i false f) = p1
        generalize lvR (rs i false g) = p2
        generalize lvR (rs i true f) = p3
        generalize lvR (rs i true g) = p4
        generalize li i f = l1
        generalize li i g = l2
        lib_nat
      · generalize lv f = p
        generalize lv g = q
        lib_nat

/-- **One value of x_i loses 3/2 leaves per x_i-leaf.** -/
theorem subbot_one (i : Nat) (f : BF) (hN : Normal i f) (hl : isLit i f = false) :
    ∃ c, 2 * lvR (rs i c f) + 3 * li i f ≤ 2 * lv f := by
  have h := subbot i f hN
  have e : eL i f = 0 := by show (match isLit i f with | true => 1 | false => 0) = 0; rw [hl]
  rw [e] at h
  match Nat.lt_or_ge (lvR (rs i false f)) (lvR (rs i true f)) with
  | Or.inl hlt =>
    refine ⟨false, Nat.le_trans ?_ h⟩
    have : 2 * lvR (rs i false f) ≤ lvR (rs i false f) + lvR (rs i true f) := by
      have e2 : 2 * lvR (rs i false f) = lvR (rs i false f) + lvR (rs i false f) := by
        generalize lvR (rs i false f) = a
        lib_nat
      rw [e2]
      exact Nat.add_le_add_left (Nat.le_of_lt hlt) _
    exact Nat.le_trans (Nat.add_le_add_right this _) (Nat.le_of_eq (Nat.add_zero _).symm)
  | Or.inr hge =>
    refine ⟨true, Nat.le_trans ?_ h⟩
    have : 2 * lvR (rs i true f) ≤ lvR (rs i false f) + lvR (rs i true f) := by
      have e2 : 2 * lvR (rs i true f) = lvR (rs i true f) + lvR (rs i true f) := by
        generalize lvR (rs i true f) = a
        lib_nat
      rw [e2]
      exact Nat.add_le_add_right hge _
    exact Nat.le_trans (Nat.add_le_add_right this _) (Nat.le_of_eq (Nat.add_zero _).symm)

end LibAccSubbot

#print axioms LibAccSubbot.lv_pos
#print axioms LibAccSubbot.rs_free
#print axioms LibAccSubbot.lvR_andR
#print axioms LibAccSubbot.lvR_orR
#print axioms LibAccSubbot.ev_andR
#print axioms LibAccSubbot.ev_orR
#print axioms LibAccSubbot.ev_rs
#print axioms LibAccSubbot.lit_cases
#print axioms LibAccSubbot.rs_lit
#print axioms LibAccSubbot.litv
#print axioms LibAccSubbot.andL
#print axioms LibAccSubbot.andRt
#print axioms LibAccSubbot.orL
#print axioms LibAccSubbot.orRt
#print axioms LibAccSubbot.arL
#print axioms LibAccSubbot.arR
#print axioms LibAccSubbot.subbot
#print axioms LibAccSubbot.subbot_one
