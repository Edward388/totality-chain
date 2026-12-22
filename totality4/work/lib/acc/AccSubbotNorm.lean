/-
  lib/acc/AccSubbotNorm.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 170 (Shrink, Sh3 amplification):
  computable normalisation for Subbotovskaya averaging. fixD i F is a function version of fix_step: it never changes
  the computed function (ev_fixD), never adds leaves (lv_fixD), and removes at least one leaf when F is not normal for
  x_i (lt_fixD). nfAll S n F repeats it on the first variable of S where F is not normal; with fuel n ≥ lv F the result
  is a constant or a formula that is normal for every variable of S (nfAll_normal), computes the same function
  (ev_nfAll) and has no more leaves (lv_nfAll).
    lit_eq, ev_fixD, lv_isLit, ar_fix2, ar_fix3, lv_fixD, lt_fixD, firstBad_none, firstBad_some, inl_ne_inr,
    ev_nfAll, lv_nfAll, nfAll_normal
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubbotPar

namespace LibAccSubbotNorm
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar

def litVal : BF → Bool
  | .lit _ b => b
  | .and _ _ => false
  | .or _ _ => false

def fixD (i : Nat) : BF → Sum Bool BF
  | .lit j b => .inr (.lit j b)
  | .and f g => match normB i f with
    | false => andR (fixD i f) (.inr g)
    | true => match normB i g with
      | false => andR (.inr f) (fixD i g)
      | true => match isLit i f && !Nat.beq (li i g) 0 with
        | true => andR (.inr f) (rs i (litVal f) g)
        | false => match isLit i g && !Nat.beq (li i f) 0 with
          | true => andR (rs i (litVal g) f) (.inr g)
          | false => .inr (.and f g)
  | .or f g => match normB i f with
    | false => orR (fixD i f) (.inr g)
    | true => match normB i g with
      | false => orR (.inr f) (fixD i g)
      | true => match isLit i f && !Nat.beq (li i g) 0 with
        | true => orR (.inr f) (rs i (!litVal f) g)
        | false => match isLit i g && !Nat.beq (li i f) 0 with
          | true => orR (rs i (!litVal g) f) (.inr g)
          | false => .inr (.or f g)

theorem lit_eq (i : Nat) (f : BF) (h : isLit i f = true) : f = .lit i (litVal f) := by
  match f, h with
  | .lit j b, h =>
    have e : j = i := LibMod.beq_true h
    rw [e]
    rfl

theorem ev_fixD (i : Nat) (x : Nat → Bool) : ∀ F : BF, evR x (fixD i F) = ev x F
  | .lit _ _ => rfl
  | .and f g => by
    show evR x (match normB i f with
      | false => andR (fixD i f) (.inr g)
      | true => match normB i g with
        | false => andR (.inr f) (fixD i g)
        | true => match isLit i f && !Nat.beq (li i g) 0 with
          | true => andR (.inr f) (rs i (litVal f) g)
          | false => match isLit i g && !Nat.beq (li i f) 0 with
            | true => andR (rs i (litVal g) f) (.inr g)
            | false => .inr (.and f g)) = (ev x f && ev x g)
    match normB i f with
    | false => rw [ev_andR, ev_fixD i x f]; rfl
    | true =>
      match normB i g with
      | false => rw [ev_andR, ev_fixD i x g]; rfl
      | true =>
        match h1 : isLit i f with
        | true =>
          match Nat.beq (li i g) 0 with
          | false =>
            show evR x (andR (.inr f) (rs i (litVal f) g)) = _
            rw [ev_andR, ev_rs]
            have e := lit_eq i f h1
            rw [e]
            exact lit_and x i (litVal f) g
          | true =>
            show evR x (match isLit i g && !Nat.beq (li i f) 0 with
              | true => andR (rs i (litVal g) f) (.inr g) | false => .inr (.and f g)) = _
            match h2 : isLit i g with
            | false => rfl
            | true =>
              match Nat.beq (li i f) 0 with
              | true => rfl
              | false =>
                show evR x (andR (rs i (litVal g) f) (.inr g)) = _
                rw [ev_andR, ev_rs]
                have e := lit_eq i g h2
                rw [e]
                exact lit_and' x i (litVal g) f
        | false =>
          show evR x (match isLit i g && !Nat.beq (li i f) 0 with
            | true => andR (rs i (litVal g) f) (.inr g) | false => .inr (.and f g)) = _
          match h2 : isLit i g with
          | false => rfl
          | true =>
            match Nat.beq (li i f) 0 with
            | true => rfl
            | false =>
              show evR x (andR (rs i (litVal g) f) (.inr g)) = _
              rw [ev_andR, ev_rs]
              have e := lit_eq i g h2
              rw [e]
              exact lit_and' x i (litVal g) f
  | .or f g => by
    show evR x (match normB i f with
      | false => orR (fixD i f) (.inr g)
      | true => match normB i g with
        | false => orR (.inr f) (fixD i g)
        | true => match isLit i f && !Nat.beq (li i g) 0 with
          | true => orR (.inr f) (rs i (!litVal f) g)
          | false => match isLit i g && !Nat.beq (li i f) 0 with
            | true => orR (rs i (!litVal g) f) (.inr g)
            | false => .inr (.or f g)) = (ev x f || ev x g)
    match normB i f with
    | false => rw [ev_orR, ev_fixD i x f]; rfl
    | true =>
      match normB i g with
      | false => rw [ev_orR, ev_fixD i x g]; rfl
      | true =>
        match h1 : isLit i f with
        | true =>
          match Nat.beq (li i g) 0 with
          | false =>
            show evR x (orR (.inr f) (rs i (!litVal f) g)) = _
            rw [ev_orR, ev_rs]
            have e := lit_eq i f h1
            rw [e]
            exact lit_or x i (litVal f) g
          | true =>
            show evR x (match isLit i g && !Nat.beq (li i f) 0 with
              | true => orR (rs i (!litVal g) f) (.inr g) | false => .inr (.or f g)) = _
            match h2 : isLit i g with
            | false => rfl
            | true =>
              match Nat.beq (li i f) 0 with
              | true => rfl
              | false =>
                show evR x (orR (rs i (!litVal g) f) (.inr g)) = _
                rw [ev_orR, ev_rs]
                have e := lit_eq i g h2
                rw [e]
                exact lit_or' x i (litVal g) f
        | false =>
          show evR x (match isLit i g && !Nat.beq (li i f) 0 with
            | true => orR (rs i (!litVal g) f) (.inr g) | false => .inr (.or f g)) = _
          match h2 : isLit i g with
          | false => rfl
          | true =>
            match Nat.beq (li i f) 0 with
            | true => rfl
            | false =>
              show evR x (orR (rs i (!litVal g) f) (.inr g)) = _
              rw [ev_orR, ev_rs]
              have e := lit_eq i g h2
              rw [e]
              exact lit_or' x i (litVal g) f

theorem lv_isLit (i : Nat) (f : BF) (h : isLit i f = true) : lv f = 1 := by
  rw [lit_eq i f h]
  rfl

theorem ar_fix2 (a r l L p : Nat) (ha : a ≤ p + r) (hr : r + l ≤ L) (hl : 1 ≤ l) (hp : p = 1) : a + 1 ≤ p + L := by
  subst hp
  exact ar_fix a r l L ha hr hl

theorem ar_fix3 (a r l L p : Nat) (ha : a ≤ r + p) (hr : r + l ≤ L) (hl : 1 ≤ l) (hp : p = 1) : a + 1 ≤ L + p := by
  subst hp
  exact Nat.le_trans (ar_fix a r l L (Nat.le_trans ha (Nat.le_of_eq (Nat.add_comm _ _))) hr hl) (Nat.le_of_eq (Nat.add_comm _ _))

theorem lv_fixD (i : Nat) : ∀ F : BF, lvR (fixD i F) ≤ lv F
  | .lit _ _ => Nat.le_refl 1
  | .and f g => by
    show lvR (match normB i f with
      | false => andR (fixD i f) (.inr g)
      | true => match normB i g with
        | false => andR (.inr f) (fixD i g)
        | true => match isLit i f && !Nat.beq (li i g) 0 with
          | true => andR (.inr f) (rs i (litVal f) g)
          | false => match isLit i g && !Nat.beq (li i f) 0 with
            | true => andR (rs i (litVal g) f) (.inr g)
            | false => .inr (.and f g)) ≤ lv f + lv g
    match normB i f with
    | false => exact Nat.le_trans (lvR_andR _ _) (Nat.add_le_add_right (lv_fixD i f) _)
    | true =>
      match normB i g with
      | false => exact Nat.le_trans (lvR_andR _ _) (Nat.add_le_add_left (lv_fixD i g) _)
      | true =>
        match isLit i f && !Nat.beq (li i g) 0 with
        | true => exact Nat.le_trans (lvR_andR _ _) (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (lvR_rs i _ g)) _)
        | false =>
          match isLit i g && !Nat.beq (li i f) 0 with
          | true => exact Nat.le_trans (lvR_andR _ _) (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) (lvR_rs i _ f)) _)
          | false => exact Nat.le_refl _
  | .or f g => by
    show lvR (match normB i f with
      | false => orR (fixD i f) (.inr g)
      | true => match normB i g with
        | false => orR (.inr f) (fixD i g)
        | true => match isLit i f && !Nat.beq (li i g) 0 with
          | true => orR (.inr f) (rs i (!litVal f) g)
          | false => match isLit i g && !Nat.beq (li i f) 0 with
            | true => orR (rs i (!litVal g) f) (.inr g)
            | false => .inr (.or f g)) ≤ lv f + lv g
    match normB i f with
    | false => exact Nat.le_trans (lvR_orR _ _) (Nat.add_le_add_right (lv_fixD i f) _)
    | true =>
      match normB i g with
      | false => exact Nat.le_trans (lvR_orR _ _) (Nat.add_le_add_left (lv_fixD i g) _)
      | true =>
        match isLit i f && !Nat.beq (li i g) 0 with
        | true => exact Nat.le_trans (lvR_orR _ _) (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (lvR_rs i _ g)) _)
        | false =>
          match isLit i g && !Nat.beq (li i f) 0 with
          | true => exact Nat.le_trans (lvR_orR _ _) (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) (lvR_rs i _ f)) _)
          | false => exact Nat.le_refl _

theorem lt_fixD (i : Nat) : ∀ F : BF, normB i F = false → lvR (fixD i F) + 1 ≤ lv F
  | .lit _ _, h => Bool.noConfusion h
  | .and f g, h => by
    show lvR (match normB i f with
      | false => andR (fixD i f) (.inr g)
      | true => match normB i g with
        | false => andR (.inr f) (fixD i g)
        | true => match isLit i f && !Nat.beq (li i g) 0 with
          | true => andR (.inr f) (rs i (litVal f) g)
          | false => match isLit i g && !Nat.beq (li i f) 0 with
            | true => andR (rs i (litVal g) f) (.inr g)
            | false => .inr (.and f g)) + 1 ≤ lv f + lv g
    have h' : (((normB i f && normB i g) && (!isLit i f || Nat.beq (li i g) 0)) && (!isLit i g || Nat.beq (li i f) 0)) = false := h
    match hf : normB i f with
    | false => exact ar_ih _ _ _ _ (lvR_andR _ _) (lt_fixD i f hf)
    | true =>
      match hg : normB i g with
      | false =>
        exact Nat.le_trans (ar_ih _ _ _ _ (Nat.le_trans (lvR_andR _ _) (Nat.le_of_eq (Nat.add_comm _ _))) (lt_fixD i g hg))
          (Nat.le_of_eq (Nat.add_comm _ _))
      | true =>
        match h1 : isLit i f, hb : Nat.beq (li i g) 0 with
        | true, false =>
          show lvR (andR (.inr f) (rs i (litVal f) g)) + 1 ≤ lv f + lv g
          exact ar_fix2 _ _ _ _ _ (lvR_andR _ _) (lvR_rs i _ g) (beq0F hb) (lv_isLit i f h1)
        | true, true =>
          show lvR (match isLit i g && !Nat.beq (li i f) 0 with
            | true => andR (rs i (litVal g) f) (.inr g) | false => .inr (.and f g)) + 1 ≤ lv f + lv g
          match h2 : isLit i g, hb2 : Nat.beq (li i f) 0 with
          | true, false =>
            show lvR (andR (rs i (litVal g) f) (.inr g)) + 1 ≤ lv f + lv g
            exact ar_fix3 _ _ _ _ _ (lvR_andR _ _) (lvR_rs i _ f) (beq0F hb2) (lv_isLit i g h2)
          | true, true => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
          | false, true => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
          | false, false => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
        | false, b0 =>
          show lvR (match isLit i g && !Nat.beq (li i f) 0 with
            | true => andR (rs i (litVal g) f) (.inr g) | false => .inr (.and f g)) + 1 ≤ lv f + lv g
          match h2 : isLit i g, hb2 : Nat.beq (li i f) 0 with
          | true, false =>
            show lvR (andR (rs i (litVal g) f) (.inr g)) + 1 ≤ lv f + lv g
            exact ar_fix3 _ _ _ _ _ (lvR_andR _ _) (lvR_rs i _ f) (beq0F hb2) (lv_isLit i g h2)
          | true, true => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
          | false, true => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
          | false, false => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
  | .or f g, h => by
    show lvR (match normB i f with
      | false => orR (fixD i f) (.inr g)
      | true => match normB i g with
        | false => orR (.inr f) (fixD i g)
        | true => match isLit i f && !Nat.beq (li i g) 0 with
          | true => orR (.inr f) (rs i (!litVal f) g)
          | false => match isLit i g && !Nat.beq (li i f) 0 with
            | true => orR (rs i (!litVal g) f) (.inr g)
            | false => .inr (.or f g)) + 1 ≤ lv f + lv g
    have h' : (((normB i f && normB i g) && (!isLit i f || Nat.beq (li i g) 0)) && (!isLit i g || Nat.beq (li i f) 0)) = false := h
    match hf : normB i f with
    | false => exact ar_ih _ _ _ _ (lvR_orR _ _) (lt_fixD i f hf)
    | true =>
      match hg : normB i g with
      | false =>
        exact Nat.le_trans (ar_ih _ _ _ _ (Nat.le_trans (lvR_orR _ _) (Nat.le_of_eq (Nat.add_comm _ _))) (lt_fixD i g hg))
          (Nat.le_of_eq (Nat.add_comm _ _))
      | true =>
        match h1 : isLit i f, hb : Nat.beq (li i g) 0 with
        | true, false =>
          show lvR (orR (.inr f) (rs i (!litVal f) g)) + 1 ≤ lv f + lv g
          exact ar_fix2 _ _ _ _ _ (lvR_orR _ _) (lvR_rs i _ g) (beq0F hb) (lv_isLit i f h1)
        | true, true =>
          show lvR (match isLit i g && !Nat.beq (li i f) 0 with
            | true => orR (rs i (!litVal g) f) (.inr g) | false => .inr (.or f g)) + 1 ≤ lv f + lv g
          match h2 : isLit i g, hb2 : Nat.beq (li i f) 0 with
          | true, false =>
            show lvR (orR (rs i (!litVal g) f) (.inr g)) + 1 ≤ lv f + lv g
            exact ar_fix3 _ _ _ _ _ (lvR_orR _ _) (lvR_rs i _ f) (beq0F hb2) (lv_isLit i g h2)
          | true, true => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
          | false, true => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
          | false, false => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
        | false, b0 =>
          show lvR (match isLit i g && !Nat.beq (li i f) 0 with
            | true => orR (rs i (!litVal g) f) (.inr g) | false => .inr (.or f g)) + 1 ≤ lv f + lv g
          match h2 : isLit i g, hb2 : Nat.beq (li i f) 0 with
          | true, false =>
            show lvR (orR (rs i (!litVal g) f) (.inr g)) + 1 ≤ lv f + lv g
            exact ar_fix3 _ _ _ _ _ (lvR_orR _ _) (lvR_rs i _ f) (beq0F hb2) (lv_isLit i g h2)
          | true, true => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
          | false, true => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'
          | false, false => rw [hf, hg, h1, hb, h2, hb2] at h'; exact Bool.noConfusion h'

def firstBad (F : BF) : List Nat → Option Nat
  | [] => none
  | k :: T => match normB k F with
    | false => some k
    | true => firstBad F T

def nfAll (S : List Nat) : Nat → BF → Sum Bool BF
  | 0, F => .inr F
  | n + 1, F => match firstBad F S with
    | none => .inr F
    | some i => match fixD i F with
      | .inl v => .inl v
      | .inr G => nfAll S n G

theorem firstBad_none (F : BF) : ∀ S : List Nat, firstBad F S = none → ∀ i, memB i S = true → normB i F = true
  | [], _, _, hi => Bool.noConfusion hi
  | k :: T, h, i, hi => by
    revert h
    show (match normB k F with | false => some k | true => firstBad F T) = none → normB i F = true
    match hk : normB k F with
    | false => exact fun h => (LibAccSubbotPar.some_ne_none k h).elim
    | true =>
      intro h
      match hb : Nat.beq i k with
      | true => rw [LibMod.beq_true hb]; exact hk
      | false =>
        have hi' : memB i T = true := by
          revert hi
          show (Nat.beq i k || memB i T) = true → memB i T = true
          rw [hb]
          exact fun h => h
        exact firstBad_none F T h i hi'

theorem firstBad_some (F : BF) (i : Nat) : ∀ S : List Nat, firstBad F S = some i → normB i F = false
  | [], h => (LibAccSubbotPar.none_ne_some i h).elim
  | k :: T, h => by
    revert h
    show (match normB k F with | false => some k | true => firstBad F T) = some i → normB i F = false
    match hk : normB k F with
    | false =>
      intro h
      rw [← Option.some.inj h]
      exact hk
    | true => exact fun h => firstBad_some F i T h

theorem inl_ne_inr (v : Bool) (G : BF) (h : (Sum.inl v : Sum Bool BF) = Sum.inr G) : False := nomatch h

theorem ev_nfAll (S : List Nat) (x : Nat → Bool) : ∀ (n : Nat) (F : BF), evR x (nfAll S n F) = ev x F
  | 0, _ => rfl
  | n + 1, F => by
    show evR x (match firstBad F S with
      | none => .inr F
      | some i => match fixD i F with
        | .inl v => .inl v
        | .inr G => nfAll S n G) = ev x F
    match firstBad F S with
    | none => rfl
    | some i =>
      show evR x (match fixD i F with | .inl v => .inl v | .inr G => nfAll S n G) = ev x F
      have e := ev_fixD i x F
      revert e
      match fixD i F with
      | .inl v => exact fun e => e
      | .inr G => exact fun e => (ev_nfAll S x n G).trans e

theorem lv_nfAll (S : List Nat) : ∀ (n : Nat) (F : BF), lvR (nfAll S n F) ≤ lv F
  | 0, _ => Nat.le_refl _
  | n + 1, F => by
    show lvR (match firstBad F S with
      | none => .inr F
      | some i => match fixD i F with
        | .inl v => .inl v
        | .inr G => nfAll S n G) ≤ lv F
    match firstBad F S with
    | none => exact Nat.le_refl _
    | some i =>
      show lvR (match fixD i F with | .inl v => .inl v | .inr G => nfAll S n G) ≤ lv F
      have e := lv_fixD i F
      revert e
      match fixD i F with
      | .inl _ => exact fun _ => Nat.zero_le _
      | .inr G => exact fun e => Nat.le_trans (lv_nfAll S n G) e

/-- **Normal for every variable.** With fuel at least the size, nfAll returns a constant or an everywhere-normal formula. -/
theorem nfAll_normal (S : List Nat) : ∀ (n : Nat) (F : BF), lv F ≤ n → ∀ G, nfAll S n F = .inr G →
    ∀ i, memB i S = true → Normal i G
  | 0, F, hn, _, _, _, _ => absurd (Nat.le_trans (lv_pos F) hn) (fun h => Nat.noConfusion (Nat.eq_zero_of_le_zero h))
  | n + 1, F, hn, G, hG, i, hi => by
    revert hG
    show (match firstBad F S with
      | none => .inr F
      | some i => match fixD i F with
        | .inl v => .inl v
        | .inr G => nfAll S n G) = Sum.inr G → Normal i G
    match hb : firstBad F S with
    | none =>
      intro hG
      have e : F = G := Sum.inr.inj hG
      rw [← e]
      exact normal_of_normB i F (firstBad_none F S hb i hi)
    | some j =>
      show (match fixD j F with | .inl v => .inl v | .inr G => nfAll S n G) = Sum.inr G → Normal i G
      have hlt := lt_fixD j F (firstBad_some F j S hb)
      revert hlt
      match fixD j F with
      | .inl v => exact fun _ h => (inl_ne_inr v G h).elim
      | .inr G' =>
        intro hlt hG
        exact nfAll_normal S n G' (Nat.le_of_succ_le_succ (Nat.le_trans hlt hn)) G hG i hi

end LibAccSubbotNorm

#print axioms LibAccSubbotNorm.lit_eq
#print axioms LibAccSubbotNorm.ev_fixD
#print axioms LibAccSubbotNorm.lv_isLit
#print axioms LibAccSubbotNorm.ar_fix2
#print axioms LibAccSubbotNorm.ar_fix3
#print axioms LibAccSubbotNorm.lv_fixD
#print axioms LibAccSubbotNorm.lt_fixD
#print axioms LibAccSubbotNorm.firstBad_none
#print axioms LibAccSubbotNorm.firstBad_some
#print axioms LibAccSubbotNorm.inl_ne_inr
#print axioms LibAccSubbotNorm.ev_nfAll
#print axioms LibAccSubbotNorm.lv_nfAll
#print axioms LibAccSubbotNorm.nfAll_normal
