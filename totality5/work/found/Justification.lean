/-
  T178. found/Justification — justification logic (Artemov's LP) as a point:
  Fitting models = worlds of the relation coordinate plus an evidence
  function; t : A holds at w iff t is evidence for A at w and A holds at all
  R-successors.
  * Application t:(A→B) → s:A → (t·s):B, sum s:A → (s+t):A, and reflection
    t:A → A on reflexive frames are valid (under the evidence closure
    conditions, which are the parameters' conditions).
  * Forgetful projection: t:A ⇒ □A — the line LP → S4 (Artemov's
    realization theorem, the converse, is cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Just

universe u

inductive Tm where
  | c : Nat → Tm
  | app : Tm → Tm → Tm
  | sum : Tm → Tm → Tm

variable {W : Type u} (R : W → W → Prop)

structure Ev (W : Type u) where
  E : Tm → (W → Prop) → W → Prop
  app : ∀ s t (A B : W → Prop) w, E s (fun v => A v → B v) w → E t A w → E (.app s t) B w
  sumL : ∀ s t A w, E s A w → E (.sum s t) A w
  sumR : ∀ s t A w, E t A w → E (.sum s t) A w

def box (A : W → Prop) (w : W) : Prop := ∀ v, R w v → A v

def jt (M : Ev W) (t : Tm) (A : W → Prop) (w : W) : Prop := M.E t A w ∧ box R A w

theorem application (M : Ev W) (s t : Tm) (A B : W → Prop) (w : W)
    (h1 : jt R M s (fun v => A v → B v) w) (h2 : jt R M t A w) : jt R M (.app s t) B w :=
  ⟨M.app s t A B w h1.1 h2.1, fun v r => h1.2 v r (h2.2 v r)⟩

theorem sum_left (M : Ev W) (s t : Tm) (A : W → Prop) (w : W) (h : jt R M s A w) : jt R M (.sum s t) A w :=
  ⟨M.sumL s t A w h.1, h.2⟩

theorem reflection (hr : ∀ w, R w w) (M : Ev W) (t : Tm) (A : W → Prop) (w : W) (h : jt R M t A w) : A w :=
  h.2 w (hr w)

/-- forgetful projection: justification ⇒ necessity -/
theorem forget (M : Ev W) (t : Tm) (A : W → Prop) (w : W) (h : jt R M t A w) : box R A w := h.2

end Just

end Found

#print axioms Found.Just.application
#print axioms Found.Just.sum_left
#print axioms Found.Just.reflection
#print axioms Found.Just.forget
