/-
  T176. found/Description — description logic ALC as a point: concepts are
  predicates on a domain, roles are values of the relation coordinate.
  The line ALC ↔ modal K (Schild): the translation ∃R.C ↦ ◇C, ∀R.C ↦ □C,
  ¬C ↦ C → ⊥ preserves extensions exactly (one role; several roles are the
  multimodal case).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Modal

namespace Found

namespace DL

universe u

inductive Concept where
  | atom : Nat → Concept
  | top : Concept
  | neg : Concept → Concept
  | and : Concept → Concept → Concept
  | or : Concept → Concept → Concept
  | some : Concept → Concept     -- ∃R.C
  | all : Concept → Concept      -- ∀R.C

variable {D : Type u} (R : D → D → Prop) (A : Nat → D → Prop)

def ext : Concept → D → Prop
  | .atom n, x => A n x
  | .top, _ => True
  | .neg c, x => ¬ ext c x
  | .and c d, x => ext c x ∧ ext d x
  | .or c d, x => ext c x ∨ ext d x
  | .some c, x => ∃ y, R x y ∧ ext c y
  | .all c, x => ∀ y, R x y → ext c y

def tr : Concept → Modal.MForm
  | .atom n => .var n
  | .top => .imp .bot .bot
  | .neg c => .imp (tr c) .bot
  | .and c d => .and (tr c) (tr d)
  | .or c d => .or (tr c) (tr d)
  | .some c => .dia (tr c)
  | .all c => .box (tr c)

theorem tr_correct : (c : Concept) → ∀ x, ext R A c x ↔ Modal.sat R (fun w n => A n w) x (tr c)
  | .atom _, _ => Iff.rfl
  | .top, _ => ⟨fun _ h => h, fun _ => trivial⟩
  | .neg c, x => ⟨fun h hc => h ((tr_correct c x).mpr hc), fun h hc => h ((tr_correct c x).mp hc)⟩
  | .and c d, x => ⟨fun h => ⟨(tr_correct c x).mp h.1, (tr_correct d x).mp h.2⟩,
                    fun h => ⟨(tr_correct c x).mpr h.1, (tr_correct d x).mpr h.2⟩⟩
  | .or c d, x => ⟨fun h => h.elim (fun a => Or.inl ((tr_correct c x).mp a)) (fun b => Or.inr ((tr_correct d x).mp b)),
                   fun h => h.elim (fun a => Or.inl ((tr_correct c x).mpr a)) (fun b => Or.inr ((tr_correct d x).mpr b))⟩
  | .some c, _ => ⟨fun ⟨y, r, h⟩ => ⟨y, r, (tr_correct c y).mp h⟩, fun ⟨y, r, h⟩ => ⟨y, r, (tr_correct c y).mpr h⟩⟩
  | .all c, _ => ⟨fun h y r => (tr_correct c y).mp (h y r), fun h y r => (tr_correct c y).mpr (h y r)⟩

/-- subsumption C ⊑ D is K-validity of the translated implication on the frame -/
theorem subsumption_iff (c d : Concept) :
    (∀ x, ext R A c x → ext R A d x) ↔ ∀ x, Modal.sat R (fun w n => A n w) x (.imp (tr c) (tr d)) :=
  ⟨fun h x hc => (tr_correct R A d x).mp (h x ((tr_correct R A c x).mpr hc)),
   fun h x hc => (tr_correct R A d x).mpr (h x ((tr_correct R A c x).mp hc))⟩

end DL

end Found

#print axioms Found.DL.tr_correct
#print axioms Found.DL.subsumption_iff
