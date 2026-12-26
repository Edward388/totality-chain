/-
  ym/GainLoss — T45, CL1-b3, step 4b, route 3, step 3-5b1g: a gain of the flux ratio with losses that stay bounded in total.
  ym/GainBox asks for a factor 1 + κ at every doubling.  Here the ratio of the box k is compared with a weight w k: the ratio divided by
  w k gains the factor 1 + κ at every doubling, and all that is asked of the weights is one positive lower bound W for all k.
    WGain, GainW   the weakened statement; W, w and the first box may depend on the coupling
    of_gain        the gain of ym/GainBox is the case w = 1
    wl_reach       the ratio itself still reaches the level ρ after finitely many steps
    cell_of        **GainW and LinkCell along B give OneCell**;  sym_one for the symmetric boxes
  Why this is the right form: the classical part of the ratio of the box k is exp(−β A_k) with A_k the least action, A_k does not
  decrease under doubling (ym/SymDouble) and is at most 16 (ym/ClassStep.spread), so weights of this form are at least exp(−16 β)
  for all k.  A rate for A_k, the open statement ym/ClassStep.Step, is then not needed.  (This paragraph is a plan; the file does not
  bound the ratio by such a weight.)
  Status: GainW and LinkCell are not proved here for any B.  Lean 4 core only, no axioms.
-/
import ym.GainBox

namespace GainLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall
open TwistBox (St)
open SU2Char (cN)
open YMChain (Pos)
open GainBox (Fl fl_mono fl_base GainCell LinkCell qb qb_big)

section
variable (B : Nat → St) (hB : ∀ k, 1 ≤ k → Big (B k))

/-- the ratio divided by the weight gains 1 + κ from the box k0 on, as long as the ratio stays below r -/
def WGain (κ r g : Q) (k0 : Nat) (w : Nat → Q) : Prop := ∀ k, k0 ≤ k → ∀ c : Q, ratO.le ratR.zero c → ratO.le (ratR.mul (ratR.add ratR.one κ) (ratR.mul (w k) c)) r →
  Fl B g k (ratR.mul (w k) c) → Fl B g (k + 1) (ratR.mul (w (k + 1)) (ratR.mul (ratR.add ratR.one κ) c))

/-- **the gain with losses bounded in total (open for the boxes used here)** -/
def GainW (κ r : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ (k0 : Nat) (W : Q) (w : Nat → Q), Pos ratR ratO W ∧ (∀ k, ratO.le W (w k)) ∧ WGain B κ r g k0 w

theorem of_gain (κ r : Q) (G : GainCell B κ r) : GainW B κ r := fun g hg => by
  obtain ⟨k0, h⟩ := G g hg
  refine ⟨k0, ratR.one, fun _ => ratR.one, one_pos, fun _ => ratO.le_refl _, fun k hk c hc hr f => ?_⟩
  rw [ratR.one_mul] at hr f ⊢
  exact h k hk c hc hr f

include hB in
/-- the growth of the ratio divided by the weight -/
theorem wl_grow (κ r ρ W : Q) (k0 : Nat) (w : Nat → Q) (hW : ratO.le ratR.zero W) (hw : ∀ k, ratO.le W (w k)) (hκ : ratO.le ratR.zero κ) (h1 : 1 ≤ k0)
    (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (g : Q) (hg : ratO.le ratR.zero g) (G : WGain B κ r g k0 w)
    (c : Q) (hc : ratO.le ratR.zero c) (f : Fl B g k0 (ratR.mul (w k0) c)) :
    ∀ n, (∃ k, k0 ≤ k ∧ Fl B g k ρ) ∨ Fl B g (k0 + n) (ratR.mul (w (k0 + n)) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c))))
  | 0 => Or.inr (fl_mono B hB g hg k0 h1 _ _ (R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul (w k0) (ratR.add c (ratR.mul ratR.zero (ratR.mul κ c))) = ratR.mul (w k0) c
    lib_ring)) f)
  | n + 1 => by
    cases wl_grow κ r ρ W k0 w hW hw hκ h1 hρ g hg G c hc f n with
    | inl h => exact Or.inl h
    | inr h =>
      have n0 := B2Box.cN_nn ratR ratO one_nn n
      have x0 := ratO.mul_nonneg _ _ n0 (ratO.mul_nonneg _ _ hκ hc)
      have d0 := LimLe.add_nn _ _ hc x0
      have hk : k0 ≤ k0 + n := Nat.le_add_right k0 n
      cases ratO.le_total (ratR.mul (ratR.add ratR.one κ) (ratR.mul (w (k0 + n)) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c))))) r with
      | inl a =>
        refine Or.inr (fl_mono B hB g hg (k0 + n + 1) (Nat.le_trans h1 (Nat.le_trans hk (Nat.le_succ _))) _ _ ?_ (G (k0 + n) hk _ d0 a h))
        have w0 := ratO.le_trans _ _ _ hW (hw (k0 + n + 1))
        apply UVRec.of_sub ratR ratO
        refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ w0 (ratO.mul_nonneg _ _ hκ x0)) (R2aAbs.leq ratR ratO _ _ ?_)
        show _ = ratR.add (ratR.mul (w (k0 + n + 1)) (ratR.mul (ratR.add ratR.one κ) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c)))))
          (ratR.neg (ratR.mul (w (k0 + n + 1)) (ratR.add c (ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.mul κ c)))))
        generalize cN ratR n = q
        generalize w (k0 + n + 1) = v
        lib_ring
      | inr a =>
        refine Or.inl ⟨k0 + n, hk, fl_mono B hB g hg (k0 + n) (Nat.le_trans h1 hk) _ _ ?_ h⟩
        generalize ratR.mul (w (k0 + n)) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c))) = d at a
        cases ratO.le_total ρ d with
        | inl b => exact b
        | inr b =>
          have u := UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ hρ a)
          have v := ratO.mul_nonneg _ _ hκ (UVRec.to_sub ratR ratO _ _ b)
          apply UVRec.of_sub ratR ratO
          refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ u v) (R2aAbs.leq ratR ratO _ _ ?_)
          lib_ring

theorem pos_ne (a b : Q) (ha : Pos ratR ratO a) (hb : Pos ratR ratO b) : ratR.mul a b ≠ ratR.zero := fun e => by
  obtain ⟨v, _, hv⟩ := part a ratR.one ha one_pos
  apply hb.2
  refine Eq.trans (b := ratR.mul (ratR.mul a v) b) ?_ (Eq.trans (b := ratR.mul v (ratR.mul a b)) (by lib_ring) ?_)
  · rw [hv]
    lib_ring
  · rw [e]
    lib_ring

include hB in
/-- **the level ρ is reached although the weights fall** -/
theorem wl_reach (κ r ρ W : Q) (k0 : Nat) (w : Nat → Q) (hW : Pos ratR ratO W) (hw : ∀ k, ratO.le W (w k)) (hκ : Pos ratR ratO κ) (h1 : 1 ≤ k0)
    (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (g : Q) (hg : ratO.le ratR.zero g) (G : WGain B κ r g k0 w) : ∃ k, k0 ≤ k ∧ Fl B g k ρ := by
  obtain ⟨c1, hc1, f1⟩ := fl_base B hB g hg k0 h1
  have w0 : Pos ratR ratO (w k0) := ⟨ratO.le_trans _ _ _ hW.1 (hw k0), fun e => hW.2 (ratO.le_antisymm _ _ (by rw [← e]; exact hw k0) hW.1)⟩
  obtain ⟨c, hc, ec⟩ := part (w k0) c1 w0 hc1
  have pk : Pos ratR ratO (ratR.mul κ c) := ⟨ratO.mul_nonneg _ _ hκ.1 hc.1, pos_ne κ c hκ hc⟩
  obtain ⟨n, hn⟩ := UpperRat.harchQ (ratR.mul W (ratR.mul κ c)) ρ (ratO.mul_nonneg _ _ hW.1 pk.1) (pos_ne W _ hW pk)
  cases wl_grow B hB κ r ρ W k0 w hW.1 hw hκ.1 h1 hρ g hg G c hc.1 (by rw [ec]; exact f1) n with
  | inl h => exact h
  | inr h =>
    refine ⟨k0 + n, Nat.le_add_right k0 n, fl_mono B hB g hg (k0 + n) (Nat.le_trans h1 (Nat.le_add_right k0 n)) _ _ ?_ h⟩
    cases ratO.le_total ρ (ratR.mul (cN ratR n) (ratR.mul W (ratR.mul κ c))) with
    | inl a =>
      refine ratO.le_trans _ _ _ a ?_
      have n0 := B2Box.cN_nn ratR ratO one_nn n
      have d1 := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (hw (k0 + n))) (ratO.mul_nonneg _ _ n0 pk.1)
      have d2 := ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ hW.1 (hw (k0 + n))) hc.1
      refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ d1 d2) ?_
      generalize cN ratR n = q
      generalize w (k0 + n) = v
      lib_ring
    | inr a => exact absurd a hn

include hB in
/-- **the weakened gain is enough** -/
theorem cell_of (κ r ρ : Q) (hκ : Pos ratR ratO κ) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (G : GainW B κ r) (H : LinkCell B ρ) : OneCell := fun g hg => by
  obtain ⟨k0, W, w, hW, hw, hG⟩ := G g hg
  obtain ⟨k1, hH⟩ := H g hg
  obtain ⟨k, hk, f⟩ := wl_reach B hB κ r ρ W (k0 + k1 + 1) w hW hw hκ (Nat.succ_le_succ (Nat.zero_le _)) hρ g hg
    (fun k h => hG k (Nat.le_trans (Nat.le_trans (Nat.le_add_right k0 k1) (Nat.le_succ _)) h))
  exact hH k (Nat.le_trans (Nat.le_trans (Nat.le_add_left k1 k0) (Nat.le_succ _)) hk) f

end

theorem sym_one (κ r ρ : Q) (hκ : Pos ratR ratO κ) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (G : GainW qb κ r) (H : LinkCell qb ρ) : OneCell :=
  cell_of qb qb_big κ r ρ hκ hρ G H

end GainLoss

#print axioms GainLoss.of_gain
#print axioms GainLoss.wl_grow
#print axioms GainLoss.wl_reach
#print axioms GainLoss.cell_of
#print axioms GainLoss.sym_one
