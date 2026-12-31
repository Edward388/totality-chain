/-
  Line Turing machines → register machines, part 3. found/TMReg — Turing
  machines on a binary tape, each tape half stored as a binary number
  (the cell next to the head is the least significant bit): a finite rule
  table δ(q, h) = (q', w, move right?), halting when there is no rule.
  One step (relational, the halves split as 2·rest + bit).  Register
  gadgets for the tape: moving a register, writing a bit onto a half
  (L := 2L + w), reading the head from a half (L = 2L' + h).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.RegIf

namespace Found

namespace TMR

open RC

def bit (b : Bool) : Nat := cond b 1 0

structure TM where
  nq : Nat
  δ : Nat → Bool → Option (Nat × Bool × Bool)

structure Cfg where
  q : Nat
  L : Nat
  h : Bool
  R : Nat

/-- one step: write w, move; the half moved from is split as 2·rest + bit -/
inductive Step (M : TM) : Cfg → Cfg → Prop where
  | right {c : Cfg} {q' : Nat} {w : Bool} {h' : Bool} {R' : Nat} :
      M.δ c.q c.h = some (q', w, true) → c.R = 2 * R' + bit h' →
      Step M c ⟨q', 2 * c.L + bit w, h', R'⟩
  | left {c : Cfg} {q' : Nat} {w : Bool} {h' : Bool} {L' : Nat} :
      M.δ c.q c.h = some (q', w, false) → c.L = 2 * L' + bit h' →
      Step M c ⟨q', L', h', 2 * c.R + bit w⟩

inductive Reach (M : TM) : Cfg → Cfg → Prop where
  | refl (c : Cfg) : Reach M c c
  | step {a b c : Cfg} : Step M a b → Reach M b c → Reach M a c

def Halted (M : TM) (c : Cfg) : Prop := M.δ c.q c.h = none

/-! ## moving a register -/

/-- x := t, t := 0 -/
def mv (x t : Nat) : Prog := .seq (clear x) (mvBack x t)

theorem mv_spec (x t : Nat) (h : x ≠ t) (s : Store) :
    ∃ s', Run (mv x t) s s' ∧ s' x = s t ∧ s' t = 0 ∧ ∀ q, q ≠ x → q ≠ t → s' q = s q :=
  match clear_ex x s with
  | ⟨s1, r1, h1, f1⟩ => match mvBack_spec x t h (s1 t) s1 rfl with
    | ⟨s2, r2, h2t, h2x, f2⟩ => ⟨s2, .seq r1 r2, by rw [h2x, h1, Nat.zero_add, f1 t (fun e => h e.symm)], h2t,
        fun q qx qt => by rw [f2 q qx qt, f1 q qx]⟩

/-- writing a bit onto a half: x := 2x + w (scratch t) -/
def push (x t : Nat) (w : Bool) : Prog := cond w (.seq (dbl x t) (.inc x)) (dbl x t)

theorem push_spec (x t : Nat) (w : Bool) (h : x ≠ t) (s : Store) :
    ∃ s', Run (push x t w) s s' ∧ s' x = 2 * s x + bit w ∧ ∀ q, q ≠ x → q ≠ t → s' q = s q :=
  match dbl_spec x t h s with
  | ⟨s1, r1, h1, _, f1⟩ => by
    cases w with
    | false => exact ⟨s1, r1, h1, f1⟩
    | true => exact ⟨upd s1 x (s1 x + 1), .seq r1 .inc, by rw [upd_eq, h1]; rfl,
        fun q qx qt => by rw [upd_ne _ _ _ _ qx, f1 q qx qt]⟩

/-- reading the head from a half: x = 2x' + h (halving block at B, x, y < B) -/
def pop (x y B : Nat) : Prog :=
  .seq (mv B x) (.seq (clear (B + 1)) (.seq (clear (B + 2))
    (.seq (.loop B (halveBody B (B + 1) (B + 2) (B + 3) (B + 4))) (.seq (mv x (B + 1)) (mv y (B + 2))))))

theorem bit_of (v : Nat) (h : v = 0 ∨ v = 1) : ∃ b, v = bit b :=
  h.elim (fun e => ⟨false, e⟩) (fun e => ⟨true, e⟩)

theorem pop_spec (x y B : Nat) (hx : x < B) (hy : y < B) (hxy : x ≠ y) (s : Store) :
    ∃ s', Run (pop x y B) s s' ∧ (∃ b, s' y = bit b ∧ s x = 2 * s' x + bit b) ∧
      ∀ q, q ≠ x → q ≠ y → Out B q → s' q = s q := by
  have nB : ∀ {z}, z < B → ∀ i, z ≠ B + i := fun hz i e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hz (e ▸ Nat.le_add_right B i))
  have nB0 : ∀ {z}, z < B → z ≠ B := fun hz e => Nat.lt_irrefl _ (e ▸ hz)
  match mv_spec B x (fun e => nB0 hx e.symm) s with
  | ⟨s1, r1, h1B, h1x, f1⟩ => match clear_ex (B + 1) s1 with
    | ⟨s2, r2, h2, f2⟩ => match clear_ex (B + 2) s2 with
      | ⟨s3, r3, h3, f3⟩ =>
        have e3B : s3 B = s x := by
          rw [f3 B (fun e => ne_off B (nelit 0 2 rfl) (by rw [Nat.add_zero]; exact e)),
            f2 B (fun e => ne_off B (nelit 0 1 rfl) (by rw [Nat.add_zero]; exact e)), h1B]
        match halve_loop B (s3 B) s3 rfl (Or.inl h3) with
        | ⟨s4, r4, _, h4s, h4b, f4⟩ =>
          match mv_spec x (B + 1) (nB hx 1) s4 with
          | ⟨s5, r5, h5x, h51, f5⟩ =>
            match mv_spec y (B + 2) (nB hy 2) s5 with
            | ⟨s6, r6, h6y, _, f6⟩ =>
              match bit_of (s4 (B + 2)) h4b with
              | ⟨b, hb⟩ =>
                have e1 : s3 (B + 1) = 0 := (f3 _ (ne_off B (nelit 1 2 rfl))).trans h2
                refine ⟨s6, .seq r1 (.seq r2 (.seq r3 (.seq r4 (.seq r5 r6)))), ⟨b, ?_, ?_⟩, ?_⟩
                · rw [h6y, f5 (B + 2) (nB hx 2).symm (ne_off B (nelit 2 1 rfl)), hb]
                · rw [f6 x hxy (nB hx 2), h5x, ← e3B, ← hb]
                  rw [e1, h3] at h4s
                  rw [h4s, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
                · intro q qx qy hq
                  rw [f6 q qy (out_ne hq 2 (ltlit 2 6 rfl)), f5 q qx (out_ne hq 1 (ltlit 1 6 rfl)), f4 q hq,
                    f3 q (out_ne hq 2 (ltlit 2 6 rfl)), f2 q (out_ne hq 1 (ltlit 1 6 rfl)),
                    f1 q (by have := out_ne hq 0 (ltlit 0 6 rfl); rw [Nat.add_zero] at this; exact this) qx]

end TMR

end Found

#print axioms Found.TMR.mv_spec
#print axioms Found.TMR.push_spec
#print axioms Found.TMR.pop_spec
#print axioms Found.TMR.bit_of
