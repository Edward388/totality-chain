/-
  lib/acc/AccMixSt.lean — T46 shared library, P vs NP cell 5' (round 1492, mixing neutral and budgeted large gates).
  Each large gate is either neutral on every unit (its count mod 6 is kept, NA) or budgeted (AccRelSt window, and on
  at the base input x0). MixI keeps, gate by gate, either the count mod 6 equal to that at x0 or the budget window;
  switching a unit keeps MixI (mix_tail, mix_step), and at the end every gate has its x0 output (same_of_mix). So
  MixI at x0 gives StF, the hypothesis of AccUnitCircFix.unit_circ_fix (stf_of_mix).
    NA, MixI (definitions); md6_shift, mix_tail, mix_step, same_of_mix, stf_of_mix
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitCircFix
import lib.acc.AccRelSt
import lib.acc.AccParCirc
namespace LibAccMixSt
set_option autoImplicit false
open LibMod (md md_add_l md_add_r)
open LibAccXm6W (cntW gW)
open LibAccPatch (ap)
open LibAccUnitW (wsum Nodup LtL len_ap)
open LibAccUnitCirc (A B Zs zs_step six_pos)
open LibAccUnitCircRel (PWR)
open LibAccUnitCircFix (SameG StF)
open LibAccRelSt (UP DN cnt_step arith_step)

/-- The gate is neutral (mod 6) on every unit of the list. -/
def NA (ws : List Nat) : List LibAccUnitCirc.Unit → Prop
  | [] => True
  | u :: us => md 6 (wsum ws u.1 u.2.2) = md 6 (wsum ws u.1 u.2.1) ∧ NA ws us

/-- Gate by gate: neutral with the x0 count mod 6, or budgeted and on at x0. -/
def MixI (x0 : List Bool) (us : List LibAccUnitCirc.Unit) (y : List Bool) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, c) :: L =>
    ((NA ws us ∧ md 6 (cntW ws y + c) = md 6 (cntW ws x0 + c)) ∨
      ((∃ q a : Nat, cntW ws y + c = 6 * q + a ∧ DN ws us + 1 ≤ a ∧ a + UP ws us ≤ 5) ∧ gW ws c x0 = true)) ∧
    MixI x0 us y L

theorem md6_shift (X Y p r : Nat) (h : X + p = Y + r) (hm : md 6 r = md 6 p) : md 6 X = md 6 Y := by
  apply LibAccParCirc.md6_cancel X Y p
  rw [h, ← md_add_r six_pos, hm, md_add_r six_pos]

theorem on_window (ws : List Nat) (c : Nat) (y : List Bool) (q a : Nat) (e : cntW ws y + c = 6 * q + a)
    (h1 : 1 ≤ a) (h2 : a ≤ 5) : gW ws c y = true := by
  show LibAccSymLCirc.gval (cntW ws y + c) = true
  apply LibAccRelNeut.gval_nz
  rw [e, Nat.add_comm, LibMod.md_add_mul six_pos, LibMod.md_of_lt six_pos (Nat.lt_succ_of_le h2)]
  exact Nat.ne_of_gt h1

theorem mix_tail (x0 : List Bool) (u : LibAccUnitCirc.Unit) (us : List LibAccUnitCirc.Unit) (y : List Bool) :
    ∀ L : List (List Nat × Nat), MixI x0 (u :: us) y L → MixI x0 us y L
  | [], _ => trivial
  | (ws, c) :: L, h => by
    refine ⟨?_, mix_tail x0 u us y L h.2⟩
    cases h.1 with
    | inl hn => exact Or.inl ⟨hn.1.2, hn.2⟩
    | inr hb =>
      refine Or.inr ⟨?_, hb.2⟩
      match hb.1 with
      | ⟨q, a, e, h1, h2⟩ =>
        refine ⟨q, a, e, Nat.le_trans ?_ h1, Nat.le_trans ?_ h2⟩
        · show DN ws us + 1 ≤ wsum ws u.1 u.2.1 + DN ws us + 1
          exact Nat.succ_le_succ (Nat.le_add_left _ _)
        · show a + UP ws us ≤ a + (wsum ws u.1 u.2.2 + UP ws us)
          exact Nat.add_le_add_left (Nat.le_add_left _ _) a

theorem mix_step (x0 : List Bool) (u : LibAccUnitCirc.Unit) (us : List LibAccUnitCirc.Unit) (y : List Bool)
    (hd : Nodup u.1) (hl : LtL y.length u.1) (hu : ap y (A u) = y) :
    ∀ L : List (List Nat × Nat), MixI x0 (u :: us) y L → MixI x0 us (ap y (B u)) L
  | [], _ => trivial
  | (ws, c) :: L, h => by
    refine ⟨?_, mix_step x0 u us y hd hl hu L h.2⟩
    have s := cnt_step ws u y hd hl hu
    have s' : (cntW ws (ap y (B u)) + c) + wsum ws u.1 u.2.1 = (cntW ws y + c) + wsum ws u.1 u.2.2 := by
      rw [show cntW ws (ap y (B u)) + c + wsum ws u.1 u.2.1 = (cntW ws (ap y (B u)) + wsum ws u.1 u.2.1) + c by lib_nat,
        s]; lib_nat
    cases h.1 with
    | inl hn =>
      exact Or.inl ⟨hn.1.2, (md6_shift _ _ _ _ s' hn.1.1).trans hn.2⟩
    | inr hb =>
      refine Or.inr ⟨?_, hb.2⟩
      match hb.1 with
      | ⟨q, a, e, h1, h2⟩ =>
        have h1' : wsum ws u.1 u.2.1 + DN ws us + 1 ≤ a := h1
        have h2' : a + (wsum ws u.1 u.2.2 + UP ws us) ≤ 5 := h2
        exact arith_step _ _ _ _ _ _ q a s' e h1' h2'

theorem same_of_mix (x0 y : List Bool) : ∀ L : List (List Nat × Nat), MixI x0 [] y L → SameG x0 y L
  | [], _ => trivial
  | (ws, c) :: L, h => by
    refine ⟨?_, same_of_mix x0 y L h.2⟩
    cases h.1 with
    | inl hn =>
      show LibAccSymLCirc.gval (cntW ws y + c) = LibAccSymLCirc.gval (cntW ws x0 + c)
      rw [LibAccUnitW.gval_md, hn.2, ← LibAccUnitW.gval_md]
    | inr hb =>
      match hb.1 with
      | ⟨q, a, e, h1, h2⟩ =>
        exact (on_window ws c y q a e h1 (Nat.le_trans (Nat.le_add_right a _) h2)).trans hb.2.symm

/-- **Mixed neutral and budgeted large gates give StF.** -/
theorem stf_of_mix (n : Nat) (L G : List (List Nat × Nat)) (x0 : List Bool) :
    ∀ (us : List LibAccUnitCirc.Unit) (y : List Bool), PWR n G us → y.length = n → Zs y us → MixI x0 us y L →
      StF L x0 us y
  | [], y, _, _, _, hm => same_of_mix x0 y L hm
  | u :: us, y, hp, hy, hz, hm => by
    have hl : LtL y.length u.1 := by rw [hy]; exact hp.1.2.1
    exact ⟨stf_of_mix n L G x0 us y hp.2.2 hy hz.2 (mix_tail x0 u us y L hm),
      stf_of_mix n L G x0 us (ap y (B u)) hp.2.2 (by rw [len_ap]; exact hy) (zs_step G u y hz.1 us hp.2.1 hz.2)
        (mix_step x0 u us y hp.1.1 hl hz.1 L hm)⟩

end LibAccMixSt
#print axioms LibAccMixSt.NA
#print axioms LibAccMixSt.MixI
#print axioms LibAccMixSt.md6_shift
#print axioms LibAccMixSt.on_window
#print axioms LibAccMixSt.mix_tail
#print axioms LibAccMixSt.mix_step
#print axioms LibAccMixSt.same_of_mix
#print axioms LibAccMixSt.stf_of_mix
