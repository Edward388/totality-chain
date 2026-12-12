/-
  T145. found/Register — register machines as a point: two-counter Minsky
  machines (universal, Minsky, cited) with small-step semantics on the
  relation coordinate.
  * Instructions: inc r, decjz r j (decrement, or jump to j if zero), halt.
  * An addition program: from (pc 0, x, y) it reaches halt with r₀ = x + y
    (by induction on y) — the line to μ-recursive addition (T81).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Reg

inductive Ins where
  | inc0 : Nat → Ins          -- r0 += 1, goto
  | dec1 : Nat → Nat → Ins    -- if r1 = 0 goto a else (r1 -= 1, goto b)
  | halt : Ins

structure Conf where
  pc : Nat
  r0 : Nat
  r1 : Nat

def fetch : List Ins → Nat → Ins
  | [], _ => .halt
  | i :: _, 0 => i
  | _ :: is, k + 1 => fetch is k

inductive Step (prog : List Ins) : Conf → Conf → Prop where
  | inc {c : Conf} {g : Nat} : fetch prog c.pc = .inc0 g → Step prog c ⟨g, c.r0 + 1, c.r1⟩
  | zero {c : Conf} {a b : Nat} : fetch prog c.pc = .dec1 a b → c.r1 = 0 → Step prog c ⟨a, c.r0, c.r1⟩
  | dec {c : Conf} {a b : Nat} {k : Nat} : fetch prog c.pc = .dec1 a b → c.r1 = k + 1 → Step prog c ⟨b, c.r0, k⟩

inductive Steps (prog : List Ins) : Conf → Conf → Prop where
  | refl (c : Conf) : Steps prog c c
  | step {a b c : Conf} : Step prog a b → Steps prog b c → Steps prog a c

theorem steps_trans {prog : List Ins} {a b c : Conf} (h : Steps prog a b) (k : Steps prog b c) : Steps prog a c := by
  induction h with
  | refl => exact k
  | step s _ ih => exact .step s (ih k)

/-- 0: if r1 = 0 goto 2 else (r1 -= 1, goto 1);  1: r0 += 1, goto 0;  2: halt -/
def addProg : List Ins := [.dec1 2 1, .inc0 0, .halt]

theorem add_runs (x : Nat) : ∀ y, Steps addProg ⟨0, x, y⟩ ⟨2, x + y, 0⟩
  | 0 => .step (.zero (a := 2) (b := 1) rfl rfl) (.refl _)
  | y + 1 => by
    have h1 : Step addProg ⟨0, x, y + 1⟩ ⟨1, x, y⟩ := .dec (a := 2) (b := 1) rfl rfl
    have h2 : Step addProg ⟨1, x, y⟩ ⟨0, x + 1, y⟩ := .inc (g := 0) rfl
    have ih := add_runs (x + 1) y
    rw [Nat.add_assoc, Nat.add_comm 1 y] at ih
    exact .step h1 (.step h2 ih)

theorem halts_at (x y : Nat) : fetch addProg (⟨2, x + y, 0⟩ : Conf).pc = .halt := rfl

end Reg

end Found

#print axioms Found.Reg.steps_trans
#print axioms Found.Reg.add_runs
#print axioms Found.Reg.halts_at
