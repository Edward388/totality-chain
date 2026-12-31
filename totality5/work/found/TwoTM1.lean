/-
  Line two-counter machines → Turing machines, part 1. found/TwoTM1 — the
  tape encodes the counters in unary around the head: x ones to the left,
  the head on a 0 separator, y ones to the right (onesOn n z = z with n ones
  pushed).  Walking over a block of ones in either direction; the Turing
  machine of a two-counter program (eight states per instruction, state
  8·pc + j), given by a rule table read off the program (rule lookup go_at).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.TMReg
import found.Minsky3

namespace Found

namespace TT

open TMR RM

theorem rtrans {M : TM} {a b c : Cfg} (h1 : TMR.Reach M a b) (h2 : TMR.Reach M b c) : TMR.Reach M a c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem sR {M : TM} {q L R q' R' : Nat} {h w h' : Bool} (hd : M.δ q h = some (q', w, true))
    (e : R = 2 * R' + bit h') : TMR.Reach M ⟨q, L, h, R⟩ ⟨q', 2 * L + bit w, h', R'⟩ :=
  .step (Step.right (c := ⟨q, L, h, R⟩) hd e) (.refl _)

theorem sL {M : TM} {q L R q' L' : Nat} {h w h' : Bool} (hd : M.δ q h = some (q', w, false))
    (e : L = 2 * L' + bit h') : TMR.Reach M ⟨q, L, h, R⟩ ⟨q', L', h', 2 * R + bit w⟩ :=
  .step (Step.left (c := ⟨q, L, h, R⟩) hd e) (.refl _)

theorem rcast {M : TM} {a : Cfg} {q L R L' R' : Nat} {hb : Bool} (r : TMR.Reach M a ⟨q, L, hb, R⟩)
    (e1 : L = L') (e2 : R = R') : TMR.Reach M a ⟨q, L', hb, R'⟩ := by
  rw [← e1, ← e2]; exact r

/-! ## blocks of ones -/

def onesOn : Nat → Nat → Nat
  | 0, z => z
  | n + 1, z => 2 * onesOn n z + 1

def ones (n : Nat) : Nat := onesOn n 0

theorem onesOn_succ : (n z : Nat) → onesOn n (2 * z + 1) = onesOn (n + 1) z
  | 0, _ => rfl
  | n + 1, z => by show 2 * onesOn n (2 * z + 1) + 1 = 2 * onesOn (n + 1) z + 1; rw [onesOn_succ n z]

theorem ones_one (n : Nat) : onesOn n 1 = ones (n + 1) := onesOn_succ n 0

/-- walking right over n+1 ones (head on the first), stopping on the 0 after them -/
theorem walkR {M : TM} {W : Nat} (hW : M.δ W true = some (W, true, true)) :
    (n L z : Nat) → TMR.Reach M ⟨W, L, true, onesOn n (2 * z)⟩ ⟨W, onesOn (n + 1) L, false, z⟩
  | 0, _, _ => sR hW rfl
  | n + 1, L, z => rtrans (sR (h' := true) hW rfl)
      (rcast (walkR hW n (2 * L + 1) z) (onesOn_succ (n + 1) L) rfl)

/-- walking left over n+1 ones -/
theorem walkL {M : TM} {W : Nat} (hW : M.δ W true = some (W, true, false)) :
    (n R z : Nat) → TMR.Reach M ⟨W, onesOn n (2 * z), true, R⟩ ⟨W, z, false, onesOn (n + 1) R⟩
  | 0, _, _ => sL hW rfl
  | n + 1, R, z => rtrans (sL (h' := true) hW rfl)
      (rcast (walkL hW n (2 * R + 1) z) rfl (onesOn_succ (n + 1) R))

/-! ## the rule table -/

abbrev Rule := Option (Nat × Bool × Bool)

def inc0R (g B : Nat) : Nat → Bool → Rule
  | 0, h => cond h none (some (B + 1, true, true))
  | 1, h => cond h (some (B + 3, false, true)) (some (B + 2, false, true))
  | 2, h => some (8 * g, h, false)
  | 3, h => cond h (some (B + 3, true, true)) (some (B + 4, true, false))
  | 4, h => cond h (some (B + 4, true, false)) (some (B + 2, false, true))
  | _ + 5, _ => none

def inc1R (g B : Nat) : Nat → Bool → Rule
  | 0, h => cond h none (some (B + 1, true, false))
  | 1, h => cond h (some (B + 3, false, false)) (some (B + 2, false, false))
  | 2, h => some (8 * g, h, true)
  | 3, h => cond h (some (B + 3, true, false)) (some (B + 4, true, true))
  | 4, h => cond h (some (B + 4, true, true)) (some (B + 2, false, false))
  | _ + 5, _ => none

def dec0R (a b B : Nat) : Nat → Bool → Rule
  | 0, h => cond h none (some (B + 1, false, false))
  | 1, h => cond h (some (B + 3, false, true)) (some (8 * a, false, true))
  | 2, _ => none
  | 3, h => cond h none (some (B + 4, true, true))
  | 4, h => cond h (some (B + 4, true, true)) (some (B + 5, false, false))
  | 5, h => cond h (some (B + 6, false, false)) none
  | 6, h => cond h (some (B + 6, true, false)) (some (B + 7, false, true))
  | 7, h => some (8 * b, h, false)
  | _ + 8, _ => none

def dec1R (a b B : Nat) : Nat → Bool → Rule
  | 0, h => cond h none (some (B + 1, false, true))
  | 1, h => cond h (some (B + 3, false, false)) (some (8 * a, false, false))
  | 2, _ => none
  | 3, h => cond h none (some (B + 4, true, false))
  | 4, h => cond h (some (B + 4, true, false)) (some (B + 5, false, true))
  | 5, h => cond h (some (B + 6, false, true)) none
  | 6, h => cond h (some (B + 6, true, true)) (some (B + 7, false, false))
  | 7, h => some (8 * b, h, true)
  | _ + 8, _ => none

def rl : Ins → Nat → Nat → Bool → Rule
  | .inc0 g, B, j, h => inc0R g B j h
  | .inc1 g, B, j, h => inc1R g B j h
  | .dec0 a b, B, j, h => dec0R a b B j h
  | .dec1 a b, B, j, h => dec1R a b B j h
  | .halt, _, _, _ => none

def go : List Ins → Nat → Nat → Bool → Rule
  | [], _, _, _ => none
  | i :: rest, off, q, h => match q with
    | 0 => rl i off 0 h
    | 1 => rl i off 1 h
    | 2 => rl i off 2 h
    | 3 => rl i off 3 h
    | 4 => rl i off 4 h
    | 5 => rl i off 5 h
    | 6 => rl i off 6 h
    | 7 => rl i off 7 h
    | k + 8 => go rest (off + 8) k h

theorem go_at : (prog : List Ins) → (off pc j : Nat) → (h : Bool) → j < 8 →
    go prog off (8 * pc + j) h = rl (fetch prog pc) (off + 8 * pc) j h
  | [], _, 0, _, _, _ => rfl
  | [], _, _ + 1, _, _, _ => rfl
  | _ :: _, _, 0, j, _, hj => match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | k + 8, hk => absurd hk (Nat.not_lt_of_le (Nat.le_add_left 8 k))
  | i :: rest, off, pc + 1, j, h, hj => by
    rw [show 8 * (pc + 1) + j = 8 * pc + j + 8 by lib_nat]
    show go rest (off + 8) (8 * pc + j) h = rl (fetch rest pc) (off + 8 * (pc + 1)) j h
    rw [show off + 8 * (pc + 1) = off + 8 + 8 * pc by lib_nat]
    exact go_at rest (off + 8) pc j h hj

/-- the Turing machine of a two-counter program -/
def tmOf (prog : List Ins) : TM := ⟨0, go prog 0⟩

theorem dl (prog : List Ins) (pc j : Nat) (h : Bool) (hj : j < 8) :
    (tmOf prog).δ (8 * pc + j) h = rl (fetch prog pc) (8 * pc) j h := by
  show go prog 0 (8 * pc + j) h = _
  rw [go_at prog 0 pc j h hj, Nat.zero_add]

end TT

end Found

#print axioms Found.TT.rtrans
#print axioms Found.TT.onesOn_succ
#print axioms Found.TT.walkR
#print axioms Found.TT.walkL
#print axioms Found.TT.go_at
#print axioms Found.TT.dl
#print axioms Found.TT.sR
#print axioms Found.TT.sL
#print axioms Found.TT.rcast
#print axioms Found.TT.ones_one
