/-
  lib/acc/AccSubbotStep.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 171 (Shrink, Sh3 amplification):
  one averaged restriction step with normalisation. inS S F (outVar S F = none: every leaf variable lies in S) is kept
  by restriction, by the constant-absorbing gates and by the normaliser (inS_rs, inS_fixD, inS_nfAll). RN S i c F
  normalises F for all of S and then fixes x_i = c. For F with all leaves in S:
  Σ_{i∈S} Σ_c L(RN S i c F) + 3·L(nfAll F) ≤ 2|S|·L(nfAll F) + 1 (avg_step), and L(nfAll F) ≤ L(F).
    inS_and, inS_or, inS_split, inS_andR, inS_orR, inS_rs, inS_fixD, inS_nfAll, avg_step
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubbotAvg
import lib.acc.AccSubbotNorm

namespace LibAccSubbotStep
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar LibAccSubbotAvg LibAccSubbotNorm

/-- result is a constant or has all leaves in S. -/
def inSR (S : List Nat) : Sum Bool BF → Prop
  | .inl _ => True
  | .inr G => outVar S G = none

def RN (S : List Nat) (i : Nat) (c : Bool) (F : BF) : Sum Bool BF :=
  match nfAll S (lv F) F with
  | .inl v => .inl v
  | .inr G => rs i c G

theorem inS_and (S : List Nat) (f g : BF) (hf : outVar S f = none) (hg : outVar S g = none) :
    outVar S (.and f g) = none := by
  show (match outVar S f with | some j => some j | none => outVar S g) = none
  rw [hf]
  exact hg

theorem inS_or (S : List Nat) (f g : BF) (hf : outVar S f = none) (hg : outVar S g = none) :
    outVar S (.or f g) = none := by
  show (match outVar S f with | some j => some j | none => outVar S g) = none
  rw [hf]
  exact hg

theorem inS_split (S : List Nat) (f g : BF)
    (h : (match outVar S f with | some j => some j | none => outVar S g) = none) :
    outVar S f = none ∧ outVar S g = none := by
  revert h
  match outVar S f with
  | some j => exact fun h => (some_ne_none j h).elim
  | none => exact fun h => ⟨rfl, h⟩

theorem inS_andR (S : List Nat) (r s : Sum Bool BF) (hr : inSR S r) (hs : inSR S s) : inSR S (andR r s) := by
  match r, s, hr, hs with
  | .inl false, _, _, _ => trivial
  | .inl true, _, _, hs => exact hs
  | .inr _, .inl false, _, _ => trivial
  | .inr _, .inl true, hr, _ => exact hr
  | .inr f, .inr g, hr, hs => exact inS_and S f g hr hs

theorem inS_orR (S : List Nat) (r s : Sum Bool BF) (hr : inSR S r) (hs : inSR S s) : inSR S (orR r s) := by
  match r, s, hr, hs with
  | .inl true, _, _, _ => trivial
  | .inl false, _, _, hs => exact hs
  | .inr _, .inl true, _, _ => trivial
  | .inr _, .inl false, hr, _ => exact hr
  | .inr f, .inr g, hr, hs => exact inS_or S f g hr hs

theorem inS_rs (S : List Nat) (i : Nat) (c : Bool) : ∀ F : BF, outVar S F = none → inSR S (rs i c F)
  | .lit j b, h => by
    match hb : Nat.beq j i with
    | true =>
      rw [LibMod.beq_true hb, rs_lit]
      trivial
    | false =>
      have h1 : li i (BF.lit j b) = 0 := by
        show (match Nat.beq j i with | true => 1 | false => 0) = 0
        rw [hb]
      rw [rs_free i c _ h1]
      exact h
  | .and f g, h =>
    match inS_split S f g h with
    | ⟨hf, hg⟩ => inS_andR S _ _ (inS_rs S i c f hf) (inS_rs S i c g hg)
  | .or f g, h =>
    match inS_split S f g h with
    | ⟨hf, hg⟩ => inS_orR S _ _ (inS_rs S i c f hf) (inS_rs S i c g hg)

theorem inS_fixD (S : List Nat) (i : Nat) : ∀ F : BF, outVar S F = none → inSR S (fixD i F)
  | .lit _ _, h => h
  | .and f g, h => by
    have hfg := inS_split S f g h
    show inSR S (match normB i f with
      | false => andR (fixD i f) (.inr g)
      | true => match normB i g with
        | false => andR (.inr f) (fixD i g)
        | true => match isLit i f && !Nat.beq (li i g) 0 with
          | true => andR (.inr f) (rs i (litVal f) g)
          | false => match isLit i g && !Nat.beq (li i f) 0 with
            | true => andR (rs i (litVal g) f) (.inr g)
            | false => .inr (.and f g))
    match normB i f with
    | false => exact inS_andR S _ _ (inS_fixD S i f hfg.1) hfg.2
    | true =>
      match normB i g with
      | false => exact inS_andR S _ _ hfg.1 (inS_fixD S i g hfg.2)
      | true =>
        match isLit i f && !Nat.beq (li i g) 0 with
        | true => exact inS_andR S _ _ hfg.1 (inS_rs S i _ g hfg.2)
        | false =>
          match isLit i g && !Nat.beq (li i f) 0 with
          | true => exact inS_andR S _ _ (inS_rs S i _ f hfg.1) hfg.2
          | false => exact h
  | .or f g, h => by
    have hfg := inS_split S f g h
    show inSR S (match normB i f with
      | false => orR (fixD i f) (.inr g)
      | true => match normB i g with
        | false => orR (.inr f) (fixD i g)
        | true => match isLit i f && !Nat.beq (li i g) 0 with
          | true => orR (.inr f) (rs i (!litVal f) g)
          | false => match isLit i g && !Nat.beq (li i f) 0 with
            | true => orR (rs i (!litVal g) f) (.inr g)
            | false => .inr (.or f g))
    match normB i f with
    | false => exact inS_orR S _ _ (inS_fixD S i f hfg.1) hfg.2
    | true =>
      match normB i g with
      | false => exact inS_orR S _ _ hfg.1 (inS_fixD S i g hfg.2)
      | true =>
        match isLit i f && !Nat.beq (li i g) 0 with
        | true => exact inS_orR S _ _ hfg.1 (inS_rs S i _ g hfg.2)
        | false =>
          match isLit i g && !Nat.beq (li i f) 0 with
          | true => exact inS_orR S _ _ (inS_rs S i _ f hfg.1) hfg.2
          | false => exact h

theorem inS_nfAll (S : List Nat) : ∀ (n : Nat) (F : BF), outVar S F = none → inSR S (nfAll S n F)
  | 0, _, h => h
  | n + 1, F, h => by
    show inSR S (match firstBad F S with
      | none => .inr F
      | some i => match fixD i F with
        | .inl v => .inl v
        | .inr G => nfAll S n G)
    match firstBad F S with
    | none => exact h
    | some i =>
      show inSR S (match fixD i F with | .inl v => .inl v | .inr G => nfAll S n G)
      have e := inS_fixD S i F h
      revert e
      match fixD i F with
      | .inl _ => exact fun _ => trivial
      | .inr G => exact fun e => inS_nfAll S n G e

/-- **Averaged step with normalisation.** -/
theorem avg_step (S : List Nat) (hS : nd S) (F : BF) (ho : outVar S F = none) :
    sumL (fun i => lvR (RN S i false F) + lvR (RN S i true F)) S + 3 * lvR (nfAll S (lv F) F) ≤
      2 * S.length * lvR (nfAll S (lv F) F) + 1 := by
  have hN := nfAll_normal S (lv F) F (Nat.le_refl _)
  have hI := inS_nfAll S (lv F) F ho
  show sumL (fun i => lvR (match nfAll S (lv F) F with | .inl v => .inl v | .inr G => rs i false G) +
      lvR (match nfAll S (lv F) F with | .inl v => .inl v | .inr G => rs i true G)) S + 3 * lvR (nfAll S (lv F) F) ≤
      2 * S.length * lvR (nfAll S (lv F) F) + 1
  revert hN hI
  match nfAll S (lv F) F with
  | .inl _ =>
    intro _ _
    show sumL (fun _ => 0 + 0) S + 3 * 0 ≤ 2 * S.length * 0 + 1
    rw [sumL_zero (fun _ => 0 + 0) (fun _ => rfl) S]
    exact Nat.zero_le _
  | .inr G =>
    intro hN hI
    exact sub_avg S hS G hI (hN G rfl)

end LibAccSubbotStep

#print axioms LibAccSubbotStep.inS_and
#print axioms LibAccSubbotStep.inS_or
#print axioms LibAccSubbotStep.inS_split
#print axioms LibAccSubbotStep.inS_andR
#print axioms LibAccSubbotStep.inS_orR
#print axioms LibAccSubbotStep.inS_rs
#print axioms LibAccSubbotStep.inS_fixD
#print axioms LibAccSubbotStep.inS_nfAll
#print axioms LibAccSubbotStep.avg_step
