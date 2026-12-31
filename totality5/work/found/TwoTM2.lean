/-
  Line two-counter machines → Turing machines, part 2. found/TwoTM2 — the
  four instruction gadgets of the Turing machine tmOf prog (found/TwoTM1),
  from the home state 8·pc with the tape (x ones | 0 | y ones):
  * inc0: write 1 on the separator and step right; if the y-block starts
    there, mark the new separator, walk to its end, append a 1 and walk back;
  * inc1: the mirror image;
  * dec0: look at the cell left of the separator; if 0 (x = 0) return to a;
    otherwise it becomes the new separator, the y-block is shifted left by
    one (old separator := 1, last 1 erased) and the machine walks back to b;
  * dec1: the mirror image.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.TwoTM1

namespace Found

namespace TT

open TMR RM

theorem rule {prog : List Ins} {pc : Nat} {i : Ins} (hf : fetch prog pc = i) (j : Nat) (h : Bool) (hj : j < 8) :
    (tmOf prog).δ (8 * pc + j) h = rl i (8 * pc) j h :=
  (dl prog pc j h hj).trans (congrArg (fun i => rl i (8 * pc) j h) hf)

theorem ltlit8 (j : Nat) (h : Nat.ble (j + 1) 8 = true) : j < 8 := Nat.le_of_ble_eq_true h

/-- the encoding of a two-counter configuration -/
def enc (c : Cf) : Cfg := ⟨8 * c.pc, ones c.r0, false, ones c.r1⟩

theorem g_inc0 (prog : List Ins) (pc g : Nat) (hf : fetch prog pc = .inc0 g) (x y : Nat) :
    TMR.Reach (tmOf prog) ⟨8 * pc, ones x, false, ones y⟩ ⟨8 * g, ones (x + 1), false, ones y⟩ := by
  have r0 : (tmOf prog).δ (8 * pc + 0) false = some (8 * pc + 1, true, true) := rule hf 0 false (ltlit8 0 rfl)
  have r1f : (tmOf prog).δ (8 * pc + 1) false = some (8 * pc + 2, false, true) := rule hf 1 false (ltlit8 1 rfl)
  have r1t : (tmOf prog).δ (8 * pc + 1) true = some (8 * pc + 3, false, true) := rule hf 1 true (ltlit8 1 rfl)
  have r2 : ∀ b, (tmOf prog).δ (8 * pc + 2) b = some (8 * g, b, false) := fun b => rule hf 2 b (ltlit8 2 rfl)
  have r3t : (tmOf prog).δ (8 * pc + 3) true = some (8 * pc + 3, true, true) := rule hf 3 true (ltlit8 3 rfl)
  have r3f : (tmOf prog).δ (8 * pc + 3) false = some (8 * pc + 4, true, false) := rule hf 3 false (ltlit8 3 rfl)
  have r4t : (tmOf prog).δ (8 * pc + 4) true = some (8 * pc + 4, true, false) := rule hf 4 true (ltlit8 4 rfl)
  have r4f : (tmOf prog).δ (8 * pc + 4) false = some (8 * pc + 2, false, true) := rule hf 4 false (ltlit8 4 rfl)
  cases y with
  | zero =>
    exact rtrans (sR r0 (R' := 0) (h' := false) rfl) (rtrans (sR r1f (R' := 0) (h' := false) rfl)
      (sL (r2 false) (L' := 2 * ones x + bit true) (h' := false) rfl))
  | succ y' =>
    refine rtrans (sR r0 (R' := ones y') (h' := true) rfl) ?_
    cases y' with
    | zero =>
      exact rtrans (sR r1t (R' := 0) (h' := false) rfl)
        (rtrans (sL r3f (L' := 2 * ones x + bit true) (h' := false) rfl)
        (rtrans (sR r4f (R' := 0) (h' := true) rfl)
          (sL (r2 true) (L' := 2 * ones x + bit true) (h' := false) rfl)))
    | succ y'' =>
      refine rtrans (sR r1t (R' := ones y'') (h' := true) rfl) ?_
      refine rtrans (walkR r3t y'' (2 * (2 * ones x + bit true) + bit false) 0) ?_
      refine rtrans (sL r3f (L' := onesOn y'' (2 * (2 * ones x + bit true) + bit false)) (h' := true) rfl) ?_
      refine rtrans (walkL r4t y'' (2 * 0 + bit true) (2 * ones x + bit true)) ?_
      refine rtrans (sR r4f (R' := onesOn y'' (2 * 0 + bit true)) (h' := true) rfl) ?_
      exact rcast (sL (r2 true) (L' := 2 * ones x + bit true) (h' := false) rfl) rfl
        (by show 2 * onesOn y'' 1 + 1 = 2 * ones (y'' + 1) + 1; rw [ones_one])

theorem g_inc1 (prog : List Ins) (pc g : Nat) (hf : fetch prog pc = .inc1 g) (x y : Nat) :
    TMR.Reach (tmOf prog) ⟨8 * pc, ones x, false, ones y⟩ ⟨8 * g, ones x, false, ones (y + 1)⟩ := by
  have r0 : (tmOf prog).δ (8 * pc + 0) false = some (8 * pc + 1, true, false) := rule hf 0 false (ltlit8 0 rfl)
  have r1f : (tmOf prog).δ (8 * pc + 1) false = some (8 * pc + 2, false, false) := rule hf 1 false (ltlit8 1 rfl)
  have r1t : (tmOf prog).δ (8 * pc + 1) true = some (8 * pc + 3, false, false) := rule hf 1 true (ltlit8 1 rfl)
  have r2 : ∀ b, (tmOf prog).δ (8 * pc + 2) b = some (8 * g, b, true) := fun b => rule hf 2 b (ltlit8 2 rfl)
  have r3t : (tmOf prog).δ (8 * pc + 3) true = some (8 * pc + 3, true, false) := rule hf 3 true (ltlit8 3 rfl)
  have r3f : (tmOf prog).δ (8 * pc + 3) false = some (8 * pc + 4, true, true) := rule hf 3 false (ltlit8 3 rfl)
  have r4t : (tmOf prog).δ (8 * pc + 4) true = some (8 * pc + 4, true, true) := rule hf 4 true (ltlit8 4 rfl)
  have r4f : (tmOf prog).δ (8 * pc + 4) false = some (8 * pc + 2, false, false) := rule hf 4 false (ltlit8 4 rfl)
  cases x with
  | zero =>
    exact rtrans (sL r0 (L' := 0) (h' := false) rfl) (rtrans (sL r1f (L' := 0) (h' := false) rfl)
      (sR (r2 false) (R' := 2 * ones y + bit true) (h' := false) rfl))
  | succ x' =>
    refine rtrans (sL r0 (L' := ones x') (h' := true) rfl) ?_
    cases x' with
    | zero =>
      exact rtrans (sL r1t (L' := 0) (h' := false) rfl)
        (rtrans (sR r3f (R' := 2 * ones y + bit true) (h' := false) rfl)
        (rtrans (sL r4f (L' := 0) (h' := true) rfl)
          (sR (r2 true) (R' := 2 * ones y + bit true) (h' := false) rfl)))
    | succ x'' =>
      refine rtrans (sL r1t (L' := ones x'') (h' := true) rfl) ?_
      refine rtrans (walkL r3t x'' (2 * (2 * ones y + bit true) + bit false) 0) ?_
      refine rtrans (sR r3f (R' := onesOn x'' (2 * (2 * ones y + bit true) + bit false)) (h' := true) rfl) ?_
      refine rtrans (walkR r4t x'' (2 * 0 + bit true) (2 * ones y + bit true)) ?_
      refine rtrans (sL r4f (L' := onesOn x'' (2 * 0 + bit true)) (h' := true) rfl) ?_
      exact rcast (sR (r2 true) (R' := 2 * ones y + bit true) (h' := false) rfl)
        (by show 2 * onesOn x'' 1 + 1 = 2 * ones (x'' + 1) + 1; rw [ones_one]) rfl

theorem g_dec0 (prog : List Ins) (pc a b : Nat) (hf : fetch prog pc = .dec0 a b) (y : Nat) :
    TMR.Reach (tmOf prog) ⟨8 * pc, ones 0, false, ones y⟩ ⟨8 * a, ones 0, false, ones y⟩ ∧
    ∀ x', TMR.Reach (tmOf prog) ⟨8 * pc, ones (x' + 1), false, ones y⟩ ⟨8 * b, ones x', false, ones y⟩ := by
  have r0 : (tmOf prog).δ (8 * pc + 0) false = some (8 * pc + 1, false, false) := rule hf 0 false (ltlit8 0 rfl)
  have r1f : (tmOf prog).δ (8 * pc + 1) false = some (8 * a, false, true) := rule hf 1 false (ltlit8 1 rfl)
  have r1t : (tmOf prog).δ (8 * pc + 1) true = some (8 * pc + 3, false, true) := rule hf 1 true (ltlit8 1 rfl)
  have r3f : (tmOf prog).δ (8 * pc + 3) false = some (8 * pc + 4, true, true) := rule hf 3 false (ltlit8 3 rfl)
  have r4t : (tmOf prog).δ (8 * pc + 4) true = some (8 * pc + 4, true, true) := rule hf 4 true (ltlit8 4 rfl)
  have r4f : (tmOf prog).δ (8 * pc + 4) false = some (8 * pc + 5, false, false) := rule hf 4 false (ltlit8 4 rfl)
  have r5t : (tmOf prog).δ (8 * pc + 5) true = some (8 * pc + 6, false, false) := rule hf 5 true (ltlit8 5 rfl)
  have r6t : (tmOf prog).δ (8 * pc + 6) true = some (8 * pc + 6, true, false) := rule hf 6 true (ltlit8 6 rfl)
  have r6f : (tmOf prog).δ (8 * pc + 6) false = some (8 * pc + 7, false, true) := rule hf 6 false (ltlit8 6 rfl)
  have r7 : ∀ c, (tmOf prog).δ (8 * pc + 7) c = some (8 * b, c, false) := fun c => rule hf 7 c (ltlit8 7 rfl)
  refine ⟨rtrans (sL r0 (L' := 0) (h' := false) rfl) (sR r1f (R' := ones y) (h' := false) rfl), fun x' => ?_⟩
  refine rtrans (sL r0 (L' := ones x') (h' := true) rfl) ?_
  refine rtrans (sR r1t (R' := ones y) (h' := false) rfl) ?_
  cases y with
  | zero =>
    exact rtrans (sR r3f (R' := 0) (h' := false) rfl)
      (rtrans (sL r4f (L' := 2 * ones x' + bit false) (h' := true) rfl)
      (rtrans (sL r5t (L' := ones x') (h' := false) rfl)
      (rtrans (sR r6f (R' := 0) (h' := false) rfl)
        (sL (r7 false) (L' := ones x') (h' := false) rfl))))
  | succ y' =>
    refine rtrans (sR r3f (R' := ones y') (h' := true) rfl) ?_
    refine rtrans (walkR r4t y' (2 * (2 * ones x' + bit false) + bit true) 0) ?_
    refine rtrans (sL r4f (L' := onesOn y' (2 * (2 * ones x' + bit false) + bit true)) (h' := true) rfl) ?_
    cases y' with
    | zero =>
      refine rtrans (sL r5t (L' := 2 * ones x' + bit false) (h' := true) rfl) ?_
      refine rtrans (walkL r6t 0 (2 * (2 * 0 + bit false) + bit false) (ones x')) ?_
      refine rtrans (sR r6f (R' := 2 * (2 * 0 + bit false) + bit false) (h' := true) rfl) ?_
      exact sL (r7 true) (L' := ones x') (h' := false) rfl
    | succ y'' =>
      have s5 := sL (M := tmOf prog) (R := 2 * 0 + bit false) r5t
        (L' := onesOn y'' (2 * (2 * ones x' + bit false) + bit true)) (h' := true) rfl
      refine rtrans (rcast s5 (onesOn_succ y'' (2 * ones x' + bit false)) rfl) ?_
      refine rtrans (walkL r6t (y'' + 1) (2 * (2 * 0 + bit false) + bit false) (ones x')) ?_
      refine rtrans (sR r6f (R' := onesOn (y'' + 1) (2 * (2 * 0 + bit false) + bit false)) (h' := true) rfl) ?_
      exact sL (r7 true) (L' := ones x') (h' := false) rfl

theorem g_dec1 (prog : List Ins) (pc a b : Nat) (hf : fetch prog pc = .dec1 a b) (x : Nat) :
    TMR.Reach (tmOf prog) ⟨8 * pc, ones x, false, ones 0⟩ ⟨8 * a, ones x, false, ones 0⟩ ∧
    ∀ y', TMR.Reach (tmOf prog) ⟨8 * pc, ones x, false, ones (y' + 1)⟩ ⟨8 * b, ones x, false, ones y'⟩ := by
  have r0 : (tmOf prog).δ (8 * pc + 0) false = some (8 * pc + 1, false, true) := rule hf 0 false (ltlit8 0 rfl)
  have r1f : (tmOf prog).δ (8 * pc + 1) false = some (8 * a, false, false) := rule hf 1 false (ltlit8 1 rfl)
  have r1t : (tmOf prog).δ (8 * pc + 1) true = some (8 * pc + 3, false, false) := rule hf 1 true (ltlit8 1 rfl)
  have r3f : (tmOf prog).δ (8 * pc + 3) false = some (8 * pc + 4, true, false) := rule hf 3 false (ltlit8 3 rfl)
  have r4t : (tmOf prog).δ (8 * pc + 4) true = some (8 * pc + 4, true, false) := rule hf 4 true (ltlit8 4 rfl)
  have r4f : (tmOf prog).δ (8 * pc + 4) false = some (8 * pc + 5, false, true) := rule hf 4 false (ltlit8 4 rfl)
  have r5t : (tmOf prog).δ (8 * pc + 5) true = some (8 * pc + 6, false, true) := rule hf 5 true (ltlit8 5 rfl)
  have r6t : (tmOf prog).δ (8 * pc + 6) true = some (8 * pc + 6, true, true) := rule hf 6 true (ltlit8 6 rfl)
  have r6f : (tmOf prog).δ (8 * pc + 6) false = some (8 * pc + 7, false, false) := rule hf 6 false (ltlit8 6 rfl)
  have r7 : ∀ c, (tmOf prog).δ (8 * pc + 7) c = some (8 * b, c, true) := fun c => rule hf 7 c (ltlit8 7 rfl)
  refine ⟨rtrans (sR r0 (R' := 0) (h' := false) rfl) (sL r1f (L' := ones x) (h' := false) rfl), fun y' => ?_⟩
  refine rtrans (sR r0 (R' := ones y') (h' := true) rfl) ?_
  refine rtrans (sL r1t (L' := ones x) (h' := false) rfl) ?_
  cases x with
  | zero =>
    exact rtrans (sL r3f (L' := 0) (h' := false) rfl)
      (rtrans (sR r4f (R' := 2 * ones y' + bit false) (h' := true) rfl)
      (rtrans (sR r5t (R' := ones y') (h' := false) rfl)
      (rtrans (sL r6f (L' := 0) (h' := false) rfl)
        (sR (r7 false) (R' := ones y') (h' := false) rfl))))
  | succ x' =>
    refine rtrans (sL r3f (L' := ones x') (h' := true) rfl) ?_
    refine rtrans (walkL r4t x' (2 * (2 * ones y' + bit false) + bit true) 0) ?_
    refine rtrans (sR r4f (R' := onesOn x' (2 * (2 * ones y' + bit false) + bit true)) (h' := true) rfl) ?_
    cases x' with
    | zero =>
      refine rtrans (sR r5t (R' := 2 * ones y' + bit false) (h' := true) rfl) ?_
      refine rtrans (walkR r6t 0 (2 * (2 * 0 + bit false) + bit false) (ones y')) ?_
      refine rtrans (sL r6f (L' := 2 * (2 * 0 + bit false) + bit false) (h' := true) rfl) ?_
      exact sR (r7 true) (R' := ones y') (h' := false) rfl
    | succ x'' =>
      have s5 := sR (M := tmOf prog) (L := 2 * 0 + bit false) r5t
        (R' := onesOn x'' (2 * (2 * ones y' + bit false) + bit true)) (h' := true) rfl
      refine rtrans (rcast s5 rfl (onesOn_succ x'' (2 * ones y' + bit false))) ?_
      refine rtrans (walkR r6t (x'' + 1) (2 * (2 * 0 + bit false) + bit false) (ones y')) ?_
      refine rtrans (sL r6f (L' := onesOn (x'' + 1) (2 * (2 * 0 + bit false) + bit false)) (h' := true) rfl) ?_
      exact sR (r7 true) (R' := ones y') (h' := false) rfl

end TT

end Found

#print axioms Found.TT.g_inc0
#print axioms Found.TT.g_inc1
#print axioms Found.TT.g_dec0
#print axioms Found.TT.g_dec1
#print axioms Found.TT.rule
#print axioms Found.TT.ltlit8
