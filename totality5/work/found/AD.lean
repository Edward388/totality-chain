/-
  T168. found/AD — determinacy as a point: games are a parameter (moves,
  length, payoff); the axiom of determinacy is the condition "every game
  is determined".
  * Finite games on Bool (alternating moves, decidable payoff) are
    determined, constructively, by induction on the length (Zermelo).
  * Full AD (infinite games on ℕ) is the condition that contradicts choice
    (ZF + AD ⊢ ¬AC, Mycielski–Steinhaus) — a line to T87/T89 (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Det

/-- I wins from history h with n moves left; `turnI` says whose move it is -/
def WinI (P : List Bool → Bool) : Nat → Bool → List Bool → Prop
  | 0, _, h => P h = true
  | n + 1, true, h => WinI P n false (true :: h) ∨ WinI P n false (false :: h)
  | n + 1, false, h => WinI P n true (true :: h) ∧ WinI P n true (false :: h)

def WinII (P : List Bool → Bool) : Nat → Bool → List Bool → Prop
  | 0, _, h => P h = false
  | n + 1, true, h => WinII P n false (true :: h) ∧ WinII P n false (false :: h)
  | n + 1, false, h => WinII P n true (true :: h) ∨ WinII P n true (false :: h)

/-- Zermelo: every finite game on Bool is determined -/
theorem determined (P : List Bool → Bool) : ∀ n t h, WinI P n t h ∨ WinII P n t h
  | 0, _, h => by
    cases e : P h
    · exact Or.inr e
    · exact Or.inl e
  | n + 1, true, h =>
    (determined P n false (true :: h)).elim (fun w => Or.inl (Or.inl w))
      (fun l1 => (determined P n false (false :: h)).elim (fun w => Or.inl (Or.inr w))
        (fun l2 => Or.inr ⟨l1, l2⟩))
  | n + 1, false, h =>
    (determined P n true (true :: h)).elim
      (fun w1 => (determined P n true (false :: h)).elim (fun w2 => Or.inl ⟨w1, w2⟩)
        (fun l2 => Or.inr (Or.inr l2)))
      (fun l1 => Or.inr (Or.inl l1))

/-- and not both -/
theorem not_both (P : List Bool → Bool) : ∀ n t h, ¬ (WinI P n t h ∧ WinII P n t h)
  | 0, _, _, ⟨a, b⟩ => Bool.noConfusion (a.symm.trans b)
  | n + 1, true, _, ⟨a, b⟩ => a.elim (fun w => not_both P n false _ ⟨w, b.1⟩) (fun w => not_both P n false _ ⟨w, b.2⟩)
  | n + 1, false, _, ⟨a, b⟩ => b.elim (fun l => not_both P n true _ ⟨a.1, l⟩) (fun l => not_both P n true _ ⟨a.2, l⟩)

/-- the AD condition for a class of (infinite) games, as a parameter -/
def AD (Game : Type) (WinsI WinsII : Game → Prop) : Prop := ∀ g, WinsI g ∨ WinsII g

end Det

end Found

#print axioms Found.Det.determined
#print axioms Found.Det.not_both
