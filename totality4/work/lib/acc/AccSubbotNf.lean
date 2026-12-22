/-
  lib/acc/AccSubbotNf.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 166 (Shrink, sub-step Sh3):
  normal form for Subbotovskaya's count. normB is the Boolean test for Normal (normal_of_normB). If a formula is not
  normal for x_i, some x_i-literal has a sibling containing x_i; substituting the literal's forced value into the
  sibling (rs) gives an equivalent formula (or constant) with strictly fewer leaves (fix_step). Supporting facts:
  restriction removes all x_i-leaves (lvR_rs), evaluation depends only on values (ev_congr), and a satisfied literal
  pins x_i (lit_and, lit_or).
    andT, andF, orT, orF, condT, condF, beq0F, li_lit, ev_congr, st_agree, lvR_rs, normal_of_li0, normal_of_normB,
    lit_and, lit_and', lit_or, lit_or', ar_fix, ar_ih, fix_step
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubbot

namespace LibAccSubbotNf
open LibAccBitSearch LibAccSubbot

def normB (i : Nat) : BF → Bool
  | .lit _ _ => true
  | .and f g => normB i f && normB i g && (!isLit i f || Nat.beq (li i g) 0) && (!isLit i g || Nat.beq (li i f) 0)
  | .or f g => normB i f && normB i g && (!isLit i f || Nat.beq (li i g) 0) && (!isLit i g || Nat.beq (li i f) 0)

theorem andT : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h
  | false, false, h => Bool.noConfusion h

theorem andF : ∀ {a b : Bool}, (a && b) = false → a = false ∨ b = false
  | true, true, h => Bool.noConfusion h
  | true, false, _ => Or.inr rfl
  | false, true, _ => Or.inl rfl
  | false, false, _ => Or.inl rfl

theorem orT : ∀ {a b : Bool}, (!a || b) = true → a = true → b = true
  | true, true, _, _ => rfl
  | true, false, h, _ => Bool.noConfusion h
  | false, true, _, _ => rfl
  | false, false, _, h => Bool.noConfusion h

theorem orF : ∀ {a b : Bool}, (!a || b) = false → a = true ∧ b = false
  | true, true, h => Bool.noConfusion h
  | true, false, _ => ⟨rfl, rfl⟩
  | false, true, h => Bool.noConfusion h
  | false, false, h => Bool.noConfusion h

theorem condT {a : Bool} {n : Nat} (h : (!a || Nat.beq n 0) = true) : a = true → n = 0 :=
  fun ha => LibMod.beq_true (orT h ha)

theorem beq0F : ∀ {n : Nat}, Nat.beq n 0 = false → 1 ≤ n
  | 0, h => Bool.noConfusion h
  | _ + 1, _ => Nat.succ_le_succ (Nat.zero_le _)

theorem condF {a : Bool} {n : Nat} (h : (!a || Nat.beq n 0) = false) : a = true ∧ 1 ≤ n :=
  match orF h with
  | ⟨ha, hn⟩ => ⟨ha, beq0F hn⟩

theorem li_lit (i : Nat) (b : Bool) : li i (.lit i b) = 1 := by
  show (match Nat.beq i i with | true => 1 | false => 0) = 1
  rw [LibAccModFlip.beq_self]

theorem ev_congr (x y : Nat → Bool) (h : ∀ j, x j = y j) : ∀ f : BF, ev x f = ev y f
  | .lit j b => by
    show (match b with | true => x j | false => !x j) = (match b with | true => y j | false => !y j)
    rw [h j]
  | .and f g => by
    show (ev x f && ev x g) = (ev y f && ev y g)
    rw [ev_congr x y h f, ev_congr x y h g]
  | .or f g => by
    show (ev x f || ev x g) = (ev y f || ev y g)
    rw [ev_congr x y h f, ev_congr x y h g]

theorem st_agree (x : Nat → Bool) (i : Nat) (b : Bool) (h : x i = b) (j : Nat) : st x i b j = x j := by
  show (match Nat.beq j i with | true => b | false => x j) = x j
  match hj : Nat.beq j i with
  | true =>
    rw [LibMod.beq_true hj]
    exact h.symm
  | false => rfl

theorem lvR_rs (i : Nat) (c : Bool) : ∀ g : BF, lvR (rs i c g) + li i g ≤ lv g
  | .lit j b => by
    match h : Nat.beq j i with
    | true =>
      rw [LibMod.beq_true h, rs_lit, li_lit]
      exact Nat.le_refl 1
    | false =>
      have h1 : li i (BF.lit j b) = 0 := by
        show (match Nat.beq j i with | true => 1 | false => 0) = 0
        rw [h]
      rw [rs_free i c _ h1, h1]
      exact Nat.le_refl 1
  | .and f g => by
    show lvR (andR (rs i c f) (rs i c g)) + (li i f + li i g) ≤ lv f + lv g
    have a := lvR_andR (rs i c f) (rs i c g)
    have hf := lvR_rs i c f
    have hg := lvR_rs i c g
    refine Nat.le_trans (Nat.add_le_add_right a _) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add hf hg))
    generalize lvR (rs i c f) = p
    generalize lvR (rs i c g) = q
    generalize li i f = l1
    generalize li i g = l2
    lib_nat
  | .or f g => by
    show lvR (orR (rs i c f) (rs i c g)) + (li i f + li i g) ≤ lv f + lv g
    have a := lvR_orR (rs i c f) (rs i c g)
    have hf := lvR_rs i c f
    have hg := lvR_rs i c g
    refine Nat.le_trans (Nat.add_le_add_right a _) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add hf hg))
    generalize lvR (rs i c f) = p
    generalize lvR (rs i c g) = q
    generalize li i f = l1
    generalize li i g = l2
    lib_nat

theorem normal_of_li0 (i : Nat) : ∀ f : BF, li i f = 0 → Normal i f
  | .lit _ _, _ => trivial
  | .and f g, h =>
    have hf : li i f = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h))
    have hg : li i g = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h))
    ⟨normal_of_li0 i f hf, normal_of_li0 i g hg, fun _ => hg, fun _ => hf⟩
  | .or f g, h =>
    have hf : li i f = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h))
    have hg : li i g = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h))
    ⟨normal_of_li0 i f hf, normal_of_li0 i g hg, fun _ => hg, fun _ => hf⟩

theorem normal_of_normB (i : Nat) : ∀ f : BF, normB i f = true → Normal i f
  | .lit _ _, _ => trivial
  | .and f g, h =>
    match andT h with
    | ⟨h3, c2⟩ => match andT h3 with
      | ⟨h4, c1⟩ => match andT h4 with
        | ⟨hf, hg⟩ => ⟨normal_of_normB i f hf, normal_of_normB i g hg, condT c1, condT c2⟩
  | .or f g, h =>
    match andT h with
    | ⟨h3, c2⟩ => match andT h3 with
      | ⟨h4, c1⟩ => match andT h4 with
        | ⟨hf, hg⟩ => ⟨normal_of_normB i f hf, normal_of_normB i g hg, condT c1, condT c2⟩

theorem lit_and (x : Nat → Bool) (i : Nat) (b : Bool) (g : BF) :
    (ev x (.lit i b) && ev (st x i b) g) = (ev x (.lit i b) && ev x g) := by
  cases b
  · show (!x i && ev (st x i false) g) = (!x i && ev x g)
    match hx : x i with
    | true => rfl
    | false => rw [ev_congr _ _ (st_agree x i false hx) g]
  · show (x i && ev (st x i true) g) = (x i && ev x g)
    match hx : x i with
    | false => rfl
    | true => rw [ev_congr _ _ (st_agree x i true hx) g]

theorem lit_and' (x : Nat → Bool) (i : Nat) (b : Bool) (f : BF) :
    (ev (st x i b) f && ev x (.lit i b)) = (ev x f && ev x (.lit i b)) := by
  cases b
  · show (ev (st x i false) f && !x i) = (ev x f && !x i)
    match hx : x i with
    | true =>
      show (ev (st x i false) f && false) = (ev x f && false)
      rw [Bool.and_false, Bool.and_false]
    | false => rw [ev_congr _ _ (st_agree x i false hx) f]
  · show (ev (st x i true) f && x i) = (ev x f && x i)
    match hx : x i with
    | false => rw [Bool.and_false, Bool.and_false]
    | true => rw [ev_congr _ _ (st_agree x i true hx) f]

theorem lit_or (x : Nat → Bool) (i : Nat) (b : Bool) (g : BF) :
    (ev x (.lit i b) || ev (st x i (!b)) g) = (ev x (.lit i b) || ev x g) := by
  cases b
  · show (!x i || ev (st x i true) g) = (!x i || ev x g)
    match hx : x i with
    | false => rfl
    | true => rw [ev_congr _ _ (st_agree x i true hx) g]
  · show (x i || ev (st x i false) g) = (x i || ev x g)
    match hx : x i with
    | true => rfl
    | false => rw [ev_congr _ _ (st_agree x i false hx) g]

theorem lit_or' (x : Nat → Bool) (i : Nat) (b : Bool) (f : BF) :
    (ev (st x i (!b)) f || ev x (.lit i b)) = (ev x f || ev x (.lit i b)) := by
  cases b
  · show (ev (st x i true) f || !x i) = (ev x f || !x i)
    match hx : x i with
    | false =>
      show (ev (st x i true) f || true) = (ev x f || true)
      rw [Bool.or_true, Bool.or_true]
    | true => rw [ev_congr _ _ (st_agree x i true hx) f]
  · show (ev (st x i false) f || x i) = (ev x f || x i)
    match hx : x i with
    | true => rw [Bool.or_true, Bool.or_true]
    | false => rw [ev_congr _ _ (st_agree x i false hx) f]

theorem ar_fix (a r l L : Nat) (ha : a ≤ 1 + r) (hr : r + l ≤ L) (hl : 1 ≤ l) : a + 1 ≤ 1 + L :=
  Nat.le_trans (Nat.add_le_add_right ha 1) (Nat.le_trans (Nat.le_of_eq (by lib_nat))
    (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left hl r) hr) 1))

theorem ar_ih (a r p q : Nat) (ha : a ≤ r + q) (hr : r + 1 ≤ p) : a + 1 ≤ p + q :=
  Nat.le_trans (Nat.add_le_add_right ha 1) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right hr q))

/-- **Normalisation step**: a formula that is not normal for x_i has an equivalent formula (or constant)
  with strictly fewer leaves. -/
theorem fix_step (i : Nat) : ∀ F : BF, normB i F = false →
    ∃ r : Sum Bool BF, (∀ x, evR x r = ev x F) ∧ lvR r + 1 ≤ lv F
  | .lit _ _, h => Bool.noConfusion h
  | .and f g, h =>
    match andF h with
    | .inr c2 =>
      match condF c2 with
      | ⟨hg, hl⟩ =>
        match lit_cases i g hg with
        | ⟨b, eg, _⟩ => by
          subst eg
          refine ⟨andR (rs i b f) (.inr (.lit i b)), fun x => ?_, ?_⟩
          · rw [ev_andR, ev_rs]
            exact lit_and' x i b f
          · have a := lvR_andR (rs i b f) (.inr (.lit i b))
            have hr := lvR_rs i b f
            refine Nat.le_trans (ar_fix _ _ _ _ (Nat.le_trans a (Nat.le_of_eq (Nat.add_comm _ _))) hr hl) (Nat.le_of_eq ?_)
            exact Nat.add_comm _ _
    | .inl h3 =>
      match andF h3 with
      | .inr c1 =>
        match condF c1 with
        | ⟨hf, hl⟩ =>
          match lit_cases i f hf with
          | ⟨b, ef, _⟩ => by
            subst ef
            refine ⟨andR (.inr (.lit i b)) (rs i b g), fun x => ?_, ?_⟩
            · rw [ev_andR, ev_rs]
              exact lit_and x i b g
            · exact ar_fix _ _ _ _ (lvR_andR (.inr (.lit i b)) (rs i b g)) (lvR_rs i b g) hl
      | .inl h4 =>
        match andF h4 with
        | .inl hf =>
          match fix_step i f hf with
          | ⟨r, hev, hlv⟩ => ⟨andR r (.inr g), fun x => by rw [ev_andR, hev x]; rfl,
              ar_ih _ _ _ _ (lvR_andR r (.inr g)) hlv⟩
        | .inr hg =>
          match fix_step i g hg with
          | ⟨r, hev, hlv⟩ => ⟨andR (.inr f) r, fun x => by rw [ev_andR, hev x]; rfl,
              Nat.le_trans (ar_ih _ _ _ _ (Nat.le_trans (lvR_andR (.inr f) r) (Nat.le_of_eq (Nat.add_comm _ _))) hlv)
                (Nat.le_of_eq (Nat.add_comm _ _))⟩
  | .or f g, h =>
    match andF h with
    | .inr c2 =>
      match condF c2 with
      | ⟨hg, hl⟩ =>
        match lit_cases i g hg with
        | ⟨b, eg, _⟩ => by
          subst eg
          refine ⟨orR (rs i (!b) f) (.inr (.lit i b)), fun x => ?_, ?_⟩
          · rw [ev_orR, ev_rs]
            exact lit_or' x i b f
          · have a := lvR_orR (rs i (!b) f) (.inr (.lit i b))
            have hr := lvR_rs i (!b) f
            refine Nat.le_trans (ar_fix _ _ _ _ (Nat.le_trans a (Nat.le_of_eq (Nat.add_comm _ _))) hr hl) (Nat.le_of_eq ?_)
            exact Nat.add_comm _ _
    | .inl h3 =>
      match andF h3 with
      | .inr c1 =>
        match condF c1 with
        | ⟨hf, hl⟩ =>
          match lit_cases i f hf with
          | ⟨b, ef, _⟩ => by
            subst ef
            refine ⟨orR (.inr (.lit i b)) (rs i (!b) g), fun x => ?_, ?_⟩
            · rw [ev_orR, ev_rs]
              exact lit_or x i b g
            · exact ar_fix _ _ _ _ (lvR_orR (.inr (.lit i b)) (rs i (!b) g)) (lvR_rs i (!b) g) hl
      | .inl h4 =>
        match andF h4 with
        | .inl hf =>
          match fix_step i f hf with
          | ⟨r, hev, hlv⟩ => ⟨orR r (.inr g), fun x => by rw [ev_orR, hev x]; rfl,
              ar_ih _ _ _ _ (lvR_orR r (.inr g)) hlv⟩
        | .inr hg =>
          match fix_step i g hg with
          | ⟨r, hev, hlv⟩ => ⟨orR (.inr f) r, fun x => by rw [ev_orR, hev x]; rfl,
              Nat.le_trans (ar_ih _ _ _ _ (Nat.le_trans (lvR_orR (.inr f) r) (Nat.le_of_eq (Nat.add_comm _ _))) hlv)
                (Nat.le_of_eq (Nat.add_comm _ _))⟩

end LibAccSubbotNf

#print axioms LibAccSubbotNf.andT
#print axioms LibAccSubbotNf.andF
#print axioms LibAccSubbotNf.orT
#print axioms LibAccSubbotNf.orF
#print axioms LibAccSubbotNf.condT
#print axioms LibAccSubbotNf.beq0F
#print axioms LibAccSubbotNf.condF
#print axioms LibAccSubbotNf.li_lit
#print axioms LibAccSubbotNf.ev_congr
#print axioms LibAccSubbotNf.st_agree
#print axioms LibAccSubbotNf.lvR_rs
#print axioms LibAccSubbotNf.normal_of_li0
#print axioms LibAccSubbotNf.normal_of_normB
#print axioms LibAccSubbotNf.lit_and
#print axioms LibAccSubbotNf.lit_and'
#print axioms LibAccSubbotNf.lit_or
#print axioms LibAccSubbotNf.lit_or'
#print axioms LibAccSubbotNf.ar_fix
#print axioms LibAccSubbotNf.ar_ih
#print axioms LibAccSubbotNf.fix_step
