/-
  ym/GainBox — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the frame of ym/FluxGain for an arbitrary sequence of boxes, and the symmetric box.
  The argument from a gain of the flux ratio to the condition One does not use the shape of the boxes.  This matters because the flux
  spread over the box L, L, L, 2L is not close to a minimum of the action, while on the box L, L, L, L its action tends to the same
  value as the measured minimum (numerics and estimates, see the notes; nothing of this is used here).
    Fl, GainAt, GainCell, LinkCell     as in ym/FluxGain, for boxes B k with all sides at least 2 from k = 1 on
    fl_reach     the gain brings the ratio to the level ρ after finitely many steps, at every coupling
    cell_of      **GainCell and LinkCell along B give OneCell**
    qb           the symmetric boxes 2^k, 2^k, 2^k, 2^k;  sym_one: the statement for them
    old          for the boxes of ym/FluxGain the statements are the ones given there
  GainCell and LinkCell are not proved here for any B.  Lean 4 core only, no axioms.
-/
import ym.FluxGain

namespace GainBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall
open TwistBox (St)
open SU2Char (cN)
open YMChain (Pos)

section
variable (B : Nat → St) (hB : ∀ k, 1 ≤ k → Big (B k))

/-- the ratio of the box k is at least c -/
def Fl (g : Q) (k : Nat) (c : Q) : Prop := Le (cm c (PF (B k) Fp (b2 g))) (PF (B k) F2 (b2 g))

include hB in
theorem fl_mono (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : 1 ≤ k) (c c' : Q) (h : ratO.le c' c) (f : Fl B g k c) : Fl B g k c' :=
  le_tran _ _ _ (cm_mono _ _ h _ (pf_nb _ (hB k hk) Fp (b2 g) (b2_nn g hg))) f

include hB in
/-- **a positive lower bound for every box** -/
theorem fl_base (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : 1 ≤ k) : ∃ c, Pos ratR ratO c ∧ Fl B g k c := by
  obtain ⟨M, M0, hM⟩ := (pf_nb _ (hB k hk) Fp (b2 g) (b2_nn g hg)).bd
  obtain ⟨e, he, e1⟩ := part (ratR.add ratR.one M) ratR.one (pos_add _ _ one_pos M0) one_pos
  refine ⟨e, he, le_of _ _ (fun m => ?_)⟩
  have z := zn_low _ (hB k hk) (TwistBox.sg F2) (b2 g) m
  have a := ratO.mul_nonneg _ _ he.1 (UVRec.to_sub ratR ratO _ _ (hM m).1)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ a he.1) (UVRec.to_sub ratR ratO _ _ z)) (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.add (ratR.add _ e) (ratR.add (PF (B k) F2 (b2 g) m) (ratR.neg ratR.one)) = ratR.add (PF (B k) F2 (b2 g) m) (ratR.neg (ratR.mul e (PF (B k) Fp (b2 g) m)))
  rw [← e1]
  lib_ring

/-! ## the statements -/

def GainAt (κ r g : Q) (k0 : Nat) : Prop := ∀ k, k0 ≤ k → ∀ c : Q, ratO.le ratR.zero c → ratO.le (ratR.mul (ratR.add ratR.one κ) c) r →
  Fl B g k c → Fl B g (k + 1) (ratR.mul (ratR.add ratR.one κ) c)
/-- the gain along the boxes B (open for the boxes used here) -/
def GainCell (κ r : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, GainAt B κ r g k0
/-- the link from the boxes B to the condition One (open for the boxes used here) -/
def LinkCell (ρ : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, ∀ k, k0 ≤ k → Fl B g k ρ → ∃ k' n, sd n = 2 ^ k' ∧ One g n

/-! ## the growth -/

include hB in
theorem fl_grow (κ r ρ : Q) (k0 : Nat) (hκ : ratO.le ratR.zero κ) (h1 : 1 ≤ k0) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (g : Q) (hg : ratO.le ratR.zero g) (G : GainAt B κ r g k0)
    (c : Q) (hc : ratO.le ratR.zero c) (f : Fl B g k0 c) : ∀ n, (∃ k, k0 ≤ k ∧ Fl B g k ρ) ∨ Fl B g (k0 + n) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c)))
  | 0 => Or.inr (fl_mono B hB g hg k0 h1 c _ (R2aAbs.leq ratR ratO _ _ (by
    show ratR.add c (ratR.mul ratR.zero (ratR.mul κ c)) = c
    lib_ring)) f)
  | n + 1 => by
    cases fl_grow κ r ρ k0 hκ h1 hρ g hg G c hc f n with
    | inl h => exact Or.inl h
    | inr h =>
      have n0 := B2Box.cN_nn ratR ratO one_nn n
      have x0 := ratO.mul_nonneg _ _ n0 (ratO.mul_nonneg _ _ hκ hc)
      have d0 := LimLe.add_nn _ _ hc x0
      have hk : k0 ≤ k0 + n := Nat.le_add_right k0 n
      cases ratO.le_total (ratR.mul (ratR.add ratR.one κ) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c)))) r with
      | inl a =>
        refine Or.inr (fl_mono B hB g hg (k0 + n + 1) (Nat.le_trans h1 (Nat.le_trans hk (Nat.le_succ _))) _ _ ?_ (G (k0 + n) hk _ d0 a h))
        apply UVRec.of_sub ratR ratO
        refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ hκ x0) (R2aAbs.leq ratR ratO _ _ ?_)
        show _ = ratR.add (ratR.mul (ratR.add ratR.one κ) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c)))) (ratR.neg (ratR.add c (ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.mul κ c))))
        generalize cN ratR n = q
        lib_ring
      | inr a =>
        refine Or.inl ⟨k0 + n, hk, fl_mono B hB g hg (k0 + n) (Nat.le_trans h1 hk) _ _ ?_ h⟩
        generalize ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c)) = d at a
        cases ratO.le_total ρ d with
        | inl b => exact b
        | inr b =>
          have u := UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ hρ a)
          have v := ratO.mul_nonneg _ _ hκ (UVRec.to_sub ratR ratO _ _ b)
          apply UVRec.of_sub ratR ratO
          refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ u v) (R2aAbs.leq ratR ratO _ _ ?_)
          lib_ring

include hB in
/-- **the level ρ is reached at every coupling** -/
theorem fl_reach (κ r ρ : Q) (k0 : Nat) (hκ : Pos ratR ratO κ) (h1 : 1 ≤ k0) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (g : Q) (hg : ratO.le ratR.zero g) (G : GainAt B κ r g k0) :
    ∃ k, k0 ≤ k ∧ Fl B g k ρ := by
  obtain ⟨c, hc, f⟩ := fl_base B hB g hg k0 h1
  have ne : ratR.mul κ c ≠ ratR.zero := fun e => by
    obtain ⟨v, _, hv⟩ := part κ ratR.one hκ one_pos
    apply hc.2
    refine Eq.trans (b := ratR.mul (ratR.mul κ v) c) ?_ (Eq.trans (b := ratR.mul v (ratR.mul κ c)) (by lib_ring) ?_)
    · rw [hv]
      lib_ring
    · rw [e]
      lib_ring
  obtain ⟨n, hn⟩ := UpperRat.harchQ (ratR.mul κ c) ρ (ratO.mul_nonneg _ _ hκ.1 hc.1) ne
  cases fl_grow B hB κ r ρ k0 hκ.1 h1 hρ g hg G c hc.1 f n with
  | inl h => exact h
  | inr h =>
    refine ⟨k0 + n, Nat.le_add_right k0 n, fl_mono B hB g hg (k0 + n) (Nat.le_trans h1 (Nat.le_add_right k0 n)) _ _ ?_ h⟩
    cases ratO.le_total ρ (ratR.mul (cN ratR n) (ratR.mul κ c)) with
    | inl a => exact ratO.le_trans _ _ _ a (le_r _ _ hc.1)
    | inr a => exact absurd a hn


include hB in
/-- **the two statements along B give OneCell** -/
theorem cell_of (κ r ρ : Q) (hκ : Pos ratR ratO κ) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (G : GainCell B κ r) (H : LinkCell B ρ) : OneCell := fun g hg => by
  obtain ⟨k0, hG⟩ := G g hg
  obtain ⟨k1, hH⟩ := H g hg
  obtain ⟨k, hk, f⟩ := fl_reach B hB κ r ρ (k0 + k1 + 1) hκ (Nat.succ_le_succ (Nat.zero_le _)) hρ g hg
    (fun k h => hG k (Nat.le_trans (Nat.le_trans (Nat.le_add_right k0 k1) (Nat.le_succ _)) h))
  exact hH k (Nat.le_trans (Nat.le_trans (Nat.le_add_left k1 k0) (Nat.le_succ _)) hk) f

end

/-! ## the symmetric boxes -/

def qb (k : Nat) : St := (2 ^ k, 2 ^ k, 2 ^ k, 2 ^ k)

theorem qb_big : ∀ k : Nat, 1 ≤ k → Big (qb k)
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | j + 1, _ => ⟨TwistRat.two_le j, TwistRat.two_le j, TwistRat.two_le j, TwistRat.two_le j⟩

theorem sym_one (κ r ρ : Q) (hκ : Pos ratR ratO κ) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (G : GainCell qb κ r) (H : LinkCell qb ρ) : OneCell :=
  cell_of qb qb_big κ r ρ hκ hρ G H

/-- the boxes of ym/FluxGain -/
theorem old (κ r : Q) : GainCell FluxGain.bk κ r ↔ FluxGain.GainCell κ r := Iff.rfl

end GainBox

#print axioms GainBox.fl_base
#print axioms GainBox.fl_reach
#print axioms GainBox.cell_of
#print axioms GainBox.sym_one
#print axioms GainBox.old
