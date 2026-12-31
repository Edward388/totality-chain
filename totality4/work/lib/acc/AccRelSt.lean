/-
  lib/acc/AccRelSt.lean — T46 shared library, P vs NP cell 5' (round 1490, budget for relatively neutral units).
  For a large gate (ws, c) and a list of units let UP be the total weight the units switch on and DN the total weight
  they switch off. If at y the gate's count is 6q + a with DN + 1 <= a and a + UP <= 5 (Bud), then in every state
  reached by switching units the count stays in 1..5 mod 6, so every large gate is on (st_of_bud, the hypothesis St
  of AccUnitCircRel.unit_circ_rel). Typical use: base counts 3 mod 6 and total change at most 2 per gate.
    UP, DN, Bud (definitions); cnt_step, arith_step, bud_tail, bud_step, allOn_of_bud, st_of_bud
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitCircRel
import lib.acc.AccRelNeut
namespace LibAccRelSt
set_option autoImplicit false
open LibMod (md)
open LibAccXm6W (cntW gW)
open LibAccPatch (ap)
open LibAccUnitW (wsum mk ff Nodup LtL cntW_mk len_ap)
open LibAccUnitCirc (A B Hd Zs zs_step six_pos)
open LibAccUnitCircRel (AllOn St PWR)

def UP (ws : List Nat) : List LibAccUnitCirc.Unit → Nat
  | [] => 0
  | u :: us => wsum ws u.1 u.2.2 + UP ws us

def DN (ws : List Nat) : List LibAccUnitCirc.Unit → Nat
  | [] => 0
  | u :: us => wsum ws u.1 u.2.1 + DN ws us

/-- Every gate of the list has its count at y in a window that the units' total changes cannot leave. -/
def Bud (us : List LibAccUnitCirc.Unit) (y : List Bool) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, c) :: L => (∃ q a : Nat, cntW ws y + c = 6 * q + a ∧ DN ws us + 1 ≤ a ∧ a + UP ws us ≤ 5) ∧ Bud us y L

theorem cnt_step (ws : List Nat) (u : LibAccUnitCirc.Unit) (y : List Bool) (hd : Nodup u.1) (hl : LtL y.length u.1)
    (hu : ap y (A u) = y) : cntW ws (ap y (B u)) + wsum ws u.1 u.2.1 = cntW ws y + wsum ws u.1 u.2.2 := by
  have hb := cntW_mk ws u.2.2 u.1 y hd hl
  have ha := cntW_mk ws u.2.1 u.1 y hd hl
  have e : ap y (mk u.1 u.2.1) = y := hu
  rw [e] at ha
  show cntW ws (ap y (mk u.1 u.2.2)) + wsum ws u.1 u.2.1 = cntW ws y + wsum ws u.1 u.2.2
  rw [hb, ha]
  generalize cntW ws (ap y (mk u.1 ff)) = Z
  generalize wsum ws u.1 u.2.1 = p
  generalize wsum ws u.1 u.2.2 = r
  lib_nat

theorem arith_step (t t' up dn U D q a : Nat) (h : t' + dn = t + up) (ht : t = 6 * q + a)
    (h1 : dn + D + 1 ≤ a) (h2 : a + (up + U) ≤ 5) : ∃ q' a' : Nat, t' = 6 * q' + a' ∧ D + 1 ≤ a' ∧ a' + U ≤ 5 := by
  match Nat.le.dest h1 with
  | ⟨k, hk⟩ =>
    refine ⟨q, D + 1 + k + up, ?_, ?_, ?_⟩
    · apply LibAccPairDelta.add_rc _ _ dn
      rw [h, ht, ← hk]
      lib_nat
    · exact Nat.le_trans (Nat.le_add_right (D + 1) k) (Nat.le_add_right (D + 1 + k) up)
    · have e : a + (up + U) = dn + (D + 1 + k + up + U) := by rw [← hk]; lib_nat
      rw [e] at h2
      exact Nat.le_trans (Nat.le_add_left (D + 1 + k + up + U) dn) h2

theorem bud_tail (u : LibAccUnitCirc.Unit) (us : List LibAccUnitCirc.Unit) (y : List Bool) :
    ∀ L : List (List Nat × Nat), Bud (u :: us) y L → Bud us y L
  | [], _ => trivial
  | (ws, c) :: L, h => by
    refine ⟨?_, bud_tail u us y L h.2⟩
    match h.1 with
    | ⟨q, a, e, h1, h2⟩ =>
      refine ⟨q, a, e, Nat.le_trans ?_ h1, Nat.le_trans ?_ h2⟩
      · show DN ws us + 1 ≤ wsum ws u.1 u.2.1 + DN ws us + 1
        exact Nat.succ_le_succ (Nat.le_add_left _ _)
      · show a + UP ws us ≤ a + (wsum ws u.1 u.2.2 + UP ws us)
        exact Nat.add_le_add_left (Nat.le_add_left _ _) a

theorem bud_step (u : LibAccUnitCirc.Unit) (us : List LibAccUnitCirc.Unit) (y : List Bool) (hd : Nodup u.1)
    (hl : LtL y.length u.1) (hu : ap y (A u) = y) :
    ∀ L : List (List Nat × Nat), Bud (u :: us) y L → Bud us (ap y (B u)) L
  | [], _ => trivial
  | (ws, c) :: L, h => by
    refine ⟨?_, bud_step u us y hd hl hu L h.2⟩
    match h.1 with
    | ⟨q, a, e, h1, h2⟩ =>
      have s := cnt_step ws u y hd hl hu
      have s' : (cntW ws (ap y (B u)) + c) + wsum ws u.1 u.2.1 = (cntW ws y + c) + wsum ws u.1 u.2.2 := by
        rw [show cntW ws (ap y (B u)) + c + wsum ws u.1 u.2.1 = (cntW ws (ap y (B u)) + wsum ws u.1 u.2.1) + c by lib_nat,
          s]; lib_nat
      have h1' : wsum ws u.1 u.2.1 + DN ws us + 1 ≤ a := h1
      have h2' : a + (wsum ws u.1 u.2.2 + UP ws us) ≤ 5 := h2
      exact arith_step _ _ _ _ _ _ q a s' e h1' h2'

theorem allOn_of_bud (y : List Bool) : ∀ L : List (List Nat × Nat), Bud [] y L → AllOn L y
  | [], _ => trivial
  | (ws, c) :: L, h => by
    refine ⟨?_, allOn_of_bud y L h.2⟩
    match h.1 with
    | ⟨q, a, e, h1, h2⟩ =>
      show LibAccSymLCirc.gval (cntW ws y + c) = true
      apply LibAccRelNeut.gval_nz
      rw [e, Nat.add_comm, LibMod.md_add_mul six_pos]
      have ha : a < 6 := Nat.lt_succ_of_le h2
      rw [LibMod.md_of_lt six_pos ha]
      exact Nat.ne_of_gt h1

/-- **Budget gives St.** -/
theorem st_of_bud (n : Nat) (L G : List (List Nat × Nat)) :
    ∀ (us : List LibAccUnitCirc.Unit) (y : List Bool), PWR n G us → y.length = n → Zs y us → Bud us y L → St L us y
  | [], y, _, _, _, hb => allOn_of_bud y L hb
  | u :: us, y, hp, hy, hz, hb => by
    have hl : LtL y.length u.1 := by rw [hy]; exact hp.1.2.1
    exact ⟨st_of_bud n L G us y hp.2.2 hy hz.2 (bud_tail u us y L hb),
      st_of_bud n L G us (ap y (B u)) hp.2.2 (by rw [len_ap]; exact hy) (zs_step G u y hz.1 us hp.2.1 hz.2)
        (bud_step u us y hp.1.1 hl hz.1 L hb)⟩

end LibAccRelSt
#print axioms LibAccRelSt.UP
#print axioms LibAccRelSt.DN
#print axioms LibAccRelSt.Bud
#print axioms LibAccRelSt.cnt_step
#print axioms LibAccRelSt.arith_step
#print axioms LibAccRelSt.bud_tail
#print axioms LibAccRelSt.bud_step
#print axioms LibAccRelSt.allOn_of_bud
#print axioms LibAccRelSt.st_of_bud
