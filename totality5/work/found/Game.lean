/-
  T117. found/Game — game semantics as a point: Hintikka's evaluation game
  for propositional formulas under a Bool valuation (verifier chooses at ∨,
  falsifier at ∧, roles swap at ¬).
  * The verifier has a winning strategy iff the formula is true, and the
    falsifier iff it is false (constructive, by induction) — truth = winning,
    the game is determined (line to T168).
  Lorenzen dialogues (intuitionistic) and game models of linear logic
  (Blass, Abramsky–Jagadeesan) are the further values (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace GameSem

inductive F where
  | var : Nat → F
  | neg : F → F
  | and : F → F → F
  | or : F → F → F

def val (v : Nat → Bool) : F → Bool
  | .var n => v n
  | .neg a => !val v a
  | .and a b => val v a && val v b
  | .or a b => val v a || val v b

mutual
/-- the verifier wins the game on φ -/
def VWin (v : Nat → Bool) : F → Prop
  | .var n => v n = true
  | .neg a => FWin v a
  | .and a b => VWin v a ∧ VWin v b
  | .or a b => VWin v a ∨ VWin v b
/-- the falsifier wins -/
def FWin (v : Nat → Bool) : F → Prop
  | .var n => v n = false
  | .neg a => VWin v a
  | .and a b => FWin v a ∨ FWin v b
  | .or a b => FWin v a ∧ FWin v b
end

theorem band_t : (a b : Bool) → ((a && b) = true ↔ a = true ∧ b = true)
  | true, true => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩
  | false, _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩

theorem band_f : (a b : Bool) → ((a && b) = false ↔ a = false ∨ b = false)
  | true, true => ⟨fun h => Bool.noConfusion h, fun h => h.elim (fun e => Bool.noConfusion e) (fun e => Bool.noConfusion e)⟩
  | true, false => ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  | false, _ => ⟨fun _ => Or.inl rfl, fun _ => rfl⟩

theorem bor_t : (a b : Bool) → ((a || b) = true ↔ a = true ∨ b = true)
  | true, _ => ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | false, true => ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  | false, false => ⟨fun h => Bool.noConfusion h, fun h => h.elim (fun e => Bool.noConfusion e) (fun e => Bool.noConfusion e)⟩

theorem bor_f : (a b : Bool) → ((a || b) = false ↔ a = false ∧ b = false)
  | true, _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩
  | false, false => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem bnot_t : (a : Bool) → ((!a) = true ↔ a = false)
  | true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false => ⟨fun _ => rfl, fun _ => rfl⟩

theorem bnot_f : (a : Bool) → ((!a) = false ↔ a = true)
  | true => ⟨fun _ => rfl, fun _ => rfl⟩
  | false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem and_iff {p q p' q' : Prop} (h1 : p ↔ p') (h2 : q ↔ q') : (p ∧ q) ↔ (p' ∧ q') :=
  ⟨fun h => ⟨h1.mp h.1, h2.mp h.2⟩, fun h => ⟨h1.mpr h.1, h2.mpr h.2⟩⟩

theorem or_iff {p q p' q' : Prop} (h1 : p ↔ p') (h2 : q ↔ q') : (p ∨ q) ↔ (p' ∨ q') :=
  ⟨fun h => h.elim (fun a => Or.inl (h1.mp a)) (fun b => Or.inr (h2.mp b)),
   fun h => h.elim (fun a => Or.inl (h1.mpr a)) (fun b => Or.inr (h2.mpr b))⟩

theorem win_iff (v : Nat → Bool) : (φ : F) →
    (VWin v φ ↔ val v φ = true) ∧ (FWin v φ ↔ val v φ = false)
  | .var _ => ⟨Iff.rfl, Iff.rfl⟩
  | .neg a => ⟨(win_iff v a).2.trans (bnot_t _).symm, (win_iff v a).1.trans (bnot_f _).symm⟩
  | .and a b => ⟨(and_iff (win_iff v a).1 (win_iff v b).1).trans (band_t _ _).symm,
                 (or_iff (win_iff v a).2 (win_iff v b).2).trans (band_f _ _).symm⟩
  | .or a b => ⟨(or_iff (win_iff v a).1 (win_iff v b).1).trans (bor_t _ _).symm,
                (and_iff (win_iff v a).2 (win_iff v b).2).trans (bor_f _ _).symm⟩

/-- the evaluation game is determined -/
theorem determined (v : Nat → Bool) (φ : F) : VWin v φ ∨ FWin v φ := by
  cases h : val v φ
  · exact Or.inr ((win_iff v φ).2.mpr h)
  · exact Or.inl ((win_iff v φ).1.mpr h)

end GameSem

end Found

#print axioms Found.GameSem.win_iff
#print axioms Found.GameSem.determined
#print axioms Found.GameSem.band_t
#print axioms Found.GameSem.band_f
#print axioms Found.GameSem.bor_t
#print axioms Found.GameSem.bor_f
#print axioms Found.GameSem.bnot_t
#print axioms Found.GameSem.bnot_f
#print axioms Found.GameSem.and_iff
#print axioms Found.GameSem.or_iff
