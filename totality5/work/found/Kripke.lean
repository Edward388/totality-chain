/-
  T192 line. found/Kripke — Kripke's theory of truth as the least fixed
  point of the strong Kleene jump (the K3 point, T140):
  * sentences with base atoms and a truth predicate T(c) on codes c
    (decode is a parameter: self-reference is allowed);
  * partial interpretations (extension, anti-extension); strong Kleene
    evaluation is monotone; the jump has a least fixed point
    (Knaster–Tarski, impredicatively);
  * the least fixed point is consistent (no code in both) and transparent
    (T(⌜φ⌝) is true/false exactly when φ is), and a Liar sentence is a gap.
  Constructive: no excluded middle is used.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (the least fixed point).
-/

namespace Found

namespace Kripke

inductive Sen where
  | atom : Nat → Sen
  | tr : Nat → Sen
  | neg : Sen → Sen
  | and : Sen → Sen → Sen
  | or : Sen → Sen → Sen

variable (base : Nat → Bool) (decode : Nat → Sen)

/-- a partial interpretation of T: extension and anti-extension -/
structure PI where
  E : Nat → Prop
  A : Nat → Prop

/-- strong Kleene: (is true, is false) -/
def tv (I : PI) : Sen → Prop × Prop
  | .atom n => (base n = true, base n = false)
  | .tr c => (I.E c, I.A c)
  | .neg s => ((tv I s).2, (tv I s).1)
  | .and s t => ((tv I s).1 ∧ (tv I t).1, (tv I s).2 ∨ (tv I t).2)
  | .or s t => ((tv I s).1 ∨ (tv I t).1, (tv I s).2 ∧ (tv I t).2)

def Le (I J : PI) : Prop := (∀ c, I.E c → J.E c) ∧ (∀ c, I.A c → J.A c)

theorem tv_mono {I J : PI} (h : Le I J) : (s : Sen) →
    ((tv base I s).1 → (tv base J s).1) ∧ ((tv base I s).2 → (tv base J s).2)
  | .atom _ => ⟨id, id⟩
  | .tr c => ⟨h.1 c, h.2 c⟩
  | .neg s => ⟨(tv_mono h s).2, (tv_mono h s).1⟩
  | .and s t => ⟨fun ⟨a, b⟩ => ⟨(tv_mono h s).1 a, (tv_mono h t).1 b⟩,
      fun x => x.elim (fun a => Or.inl ((tv_mono h s).2 a)) (fun b => Or.inr ((tv_mono h t).2 b))⟩
  | .or s t => ⟨fun x => x.elim (fun a => Or.inl ((tv_mono h s).1 a)) (fun b => Or.inr ((tv_mono h t).1 b)),
      fun ⟨a, b⟩ => ⟨(tv_mono h s).2 a, (tv_mono h t).2 b⟩⟩

/-- the Kripke jump -/
def jump (I : PI) : PI := ⟨fun c => (tv base I (decode c)).1, fun c => (tv base I (decode c)).2⟩

theorem jump_mono {I J : PI} (h : Le I J) : Le (jump base decode I) (jump base decode J) :=
  ⟨fun c => (tv_mono base h (decode c)).1, fun c => (tv_mono base h (decode c)).2⟩

def Pre (I : PI) : Prop := Le (jump base decode I) I

/-- the least fixed point (Knaster–Tarski) -/
def lfp : PI := ⟨fun c => ∀ I, Pre base decode I → I.E c, fun c => ∀ I, Pre base decode I → I.A c⟩

theorem lfp_le (I : PI) (h : Pre base decode I) : Le (lfp base decode) I := ⟨fun _ x => x I h, fun _ x => x I h⟩

theorem lfp_pre : Pre base decode (lfp base decode) :=
  ⟨fun c hc I hI => hI.1 c ((jump_mono base decode (lfp_le base decode I hI)).1 c hc),
   fun c hc I hI => hI.2 c ((jump_mono base decode (lfp_le base decode I hI)).2 c hc)⟩

theorem lfp_post : Le (lfp base decode) (jump base decode (lfp base decode)) :=
  lfp_le base decode _ (jump_mono base decode (lfp_pre base decode))

/-- transparency: T(c) is true / false at the fixed point exactly when the sentence coded by c is -/
theorem transparent (c : Nat) :
    ((lfp base decode).E c ↔ (tv base (lfp base decode) (decode c)).1) ∧
    ((lfp base decode).A c ↔ (tv base (lfp base decode) (decode c)).2) :=
  ⟨⟨(lfp_post base decode).1 c, (lfp_pre base decode).1 c⟩, ⟨(lfp_post base decode).2 c, (lfp_pre base decode).2 c⟩⟩

/-- the consistent part: (E ∧ ¬A, A ∧ ¬E) -/
def cons (I : PI) : PI := ⟨fun c => I.E c ∧ ¬ I.A c, fun c => I.A c ∧ ¬ I.E c⟩

theorem no_clash (I : PI) : (s : Sen) →
    ((tv base (cons I) s).1 → ¬ (tv base I s).2) ∧ ((tv base (cons I) s).2 → ¬ (tv base I s).1)
  | .atom _ => ⟨fun h h' => Bool.noConfusion (h.symm.trans h'), fun h h' => Bool.noConfusion (h'.symm.trans h)⟩
  | .tr _ => ⟨fun h h' => h.2 h', fun h h' => h.2 h'⟩
  | .neg s => ⟨(no_clash I s).2, (no_clash I s).1⟩
  | .and s t => ⟨fun ⟨a, b⟩ h' => h'.elim ((no_clash I s).1 a) ((no_clash I t).1 b),
      fun h ⟨a, b⟩ => h.elim (fun x => (no_clash I s).2 x a) (fun y => (no_clash I t).2 y b)⟩
  | .or s t => ⟨fun h ⟨a, b⟩ => h.elim (fun x => (no_clash I s).1 x a) (fun y => (no_clash I t).1 y b),
      fun ⟨a, b⟩ h' => h'.elim ((no_clash I s).2 a) ((no_clash I t).2 b)⟩

/-- the least fixed point is consistent -/
theorem consistent (c : Nat) : ¬ ((lfp base decode).E c ∧ (lfp base decode).A c) := by
  have hle : Le (cons (lfp base decode)) (lfp base decode) := ⟨fun _ h => h.1, fun _ h => h.1⟩
  have hpre : Pre base decode (cons (lfp base decode)) :=
    ⟨fun c' hc => ⟨(lfp_pre base decode).1 c' ((jump_mono base decode hle).1 c' hc),
        fun ha => (no_clash base (lfp base decode) (decode c')).1 hc ((lfp_post base decode).2 c' ha)⟩,
     fun c' hc => ⟨(lfp_pre base decode).2 c' ((jump_mono base decode hle).2 c' hc),
        fun he => (no_clash base (lfp base decode) (decode c')).2 hc ((lfp_post base decode).1 c' he)⟩⟩
  exact fun ⟨he, ha⟩ => ((lfp_le base decode _ hpre).1 c he).2 ha

/-- a Liar sentence (decode c = ¬T(c)) is a truth-value gap -/
theorem liar_gap (c : Nat) (hl : decode c = .neg (.tr c)) :
    ¬ (lfp base decode).E c ∧ ¬ (lfp base decode).A c := by
  have t := transparent base decode c
  rw [hl] at t
  exact ⟨fun he => consistent base decode c ⟨he, t.1.mp he⟩, fun ha => consistent base decode c ⟨t.2.mp ha, ha⟩⟩

end Kripke

end Found

#print axioms Found.Kripke.transparent
#print axioms Found.Kripke.consistent
#print axioms Found.Kripke.liar_gap
#print axioms Found.Kripke.tv_mono
#print axioms Found.Kripke.jump_mono
#print axioms Found.Kripke.lfp_le
#print axioms Found.Kripke.lfp_pre
#print axioms Found.Kripke.lfp_post
#print axioms Found.Kripke.no_clash
