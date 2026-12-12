/-
  T190 (Lindström), part 2. found/Lin2 — Ehrenfeucht–Fraïssé equivalence
  for a finite relational vocabulary τ (symbols with arities): valuations
  v (in A) and w (in B) are 0-equivalent on k variables when they satisfy
  the same τ-atoms on the first k variables, and (n+1)-equivalent when
  moreover every extension on one side is matched by an extension on the
  other side up to n-equivalence on k + 1 variables. n-equivalence
  preserves every formula of quantifier rank ≤ n in the τ-atoms on the
  first k variables.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Lin1
import found.FOClassicalT

namespace Found

namespace Lind

open FO FOCT

section EF

variable {A B : Type} (RA : Nat → List A → Prop) (RB : Nat → List B → Prop) (τ : List (Nat × Nat))

def lenN : List Nat → Nat
  | [] => 0
  | _ :: l => lenN l + 1

/-- a τ-atom on the first k variables -/
def AtOK (k r : Nat) (l : List Nat) : Prop := (r, lenN l) ∈ τ ∧ ∀ i, i ∈ l → i < k

def Atm (k : Nat) (v : Nat → A) (w : Nat → B) : Prop :=
  ∀ r l, AtOK τ k r l → (RA r (mapD v l) ↔ RB r (mapD w l))

def EQ : Nat → Nat → (Nat → A) → (Nat → B) → Prop
  | 0, k, v, w => Atm RA RB τ k v w
  | n + 1, k, v, w => Atm RA RB τ k v w ∧ (∀ a, ∃ b, EQ n (k + 1) (ext v a) (ext w b)) ∧
      (∀ b, ∃ a, EQ n (k + 1) (ext v a) (ext w b))

theorem eq_atm : (n k : Nat) → {v : Nat → A} → {w : Nat → B} → EQ RA RB τ n k v w → Atm RA RB τ k v w
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => h.1

/-- formulas of quantifier rank ≤ n in τ-atoms on the first k variables -/
def Frag : Fm → Nat → Nat → Prop
  | .atom r l, _, k => AtOK τ k r l
  | .bot, _, _ => True
  | .conj a b, n, k => Frag a n k ∧ Frag b n k
  | .disj a b, n, k => Frag a n k ∧ Frag b n k
  | .imp a b, n, k => Frag a n k ∧ Frag b n k
  | .all a, n, k => match n with
    | 0 => False
    | n + 1 => Frag a n (k + 1)
  | .ex a, n, k => match n with
    | 0 => False
    | n + 1 => Frag a n (k + 1)

/-- n-equivalence preserves the fragment -/
theorem eq_pres : (φ : Fm) → (n k : Nat) → {v : Nat → A} → {w : Nat → B} → EQ RA RB τ n k v w →
    Frag τ φ n k → (Sat RA φ v ↔ Sat RB φ w)
  | .atom r l, n, k, _, _, h, f => eq_atm RA RB τ n k h r l f
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .conj a b, n, k, _, _, h, f => ⟨fun ⟨x, y⟩ => ⟨(eq_pres a n k h f.1).1 x, (eq_pres b n k h f.2).1 y⟩,
      fun ⟨x, y⟩ => ⟨(eq_pres a n k h f.1).2 x, (eq_pres b n k h f.2).2 y⟩⟩
  | .disj a b, n, k, _, _, h, f => ⟨fun o => o.elim (fun x => .inl ((eq_pres a n k h f.1).1 x)) (fun y => .inr ((eq_pres b n k h f.2).1 y)),
      fun o => o.elim (fun x => .inl ((eq_pres a n k h f.1).2 x)) (fun y => .inr ((eq_pres b n k h f.2).2 y))⟩
  | .imp a b, n, k, _, _, h, f => ⟨fun g x => (eq_pres b n k h f.2).1 (g ((eq_pres a n k h f.1).2 x)),
      fun g x => (eq_pres b n k h f.2).2 (g ((eq_pres a n k h f.1).1 x))⟩
  | .all _, 0, _, _, _, _, f => f.elim
  | .all a, n + 1, k, _, _, h, f => ⟨fun g e => match h.2.2 e with
        | ⟨d, hd⟩ => (eq_pres a n (k + 1) hd f).1 (g d),
      fun g d => match h.2.1 d with
        | ⟨e, he⟩ => (eq_pres a n (k + 1) he f).2 (g e)⟩
  | .ex _, 0, _, _, _, _, f => f.elim
  | .ex a, n + 1, k, _, _, h, f => ⟨fun ⟨d, x⟩ => match h.2.1 d with
        | ⟨e, he⟩ => ⟨e, (eq_pres a n (k + 1) he f).1 x⟩,
      fun ⟨e, x⟩ => match h.2.2 e with
        | ⟨d, hd⟩ => ⟨d, (eq_pres a n (k + 1) hd f).2 x⟩⟩

end EF

end Lind

end Found

#print axioms Found.Lind.eq_atm
#print axioms Found.Lind.eq_pres
