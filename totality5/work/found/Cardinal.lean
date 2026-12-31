/-
  T106 (b), slice N3a. found/Cardinal — in the classical point:
  * the strict order of the Zermelo well-order is well-founded (recursion
    along it is WellFounded.fix);
  * cardinal comparability: for any two types one injects into the other
    (transfinite recursion assigning to each x the first unused element).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.WellOrder

namespace Found

namespace Card

open CP WO

variable (K : Classical')

def Lt' {α : Type} (x y : α) : Prop := Le K x y ∧ ¬ Le K y x

theorem wf (α : Type) : WellFounded (Lt' K (α := α)) := by
  refine ⟨fun x => dne K _ (fun hx => ?_)⟩
  match least K (fun z => ¬ Acc (Lt' K) z) ⟨x, hx⟩ with
  | ⟨m, hm, hl⟩ =>
    exact hm (.intro m (fun y hy => dne K _ (fun hny => hy.2 (hl y hny))))

def Inj {α β : Type} (f : α → β) : Prop := ∀ x y, f x = f y → x = y

section Comp
variable {α β : Type}

def isSomeB : Option β → Bool
  | some _ => true
  | none => false

theorem some_ne_none {b : β} (e : some b = none) : False := Bool.noConfusion (congrArg isSomeB e)

def Used (x : α) (rec : ∀ y, Lt' K y x → Option β) (b : β) : Prop := ∃ y, ∃ h : Lt' K y x, rec y h = some b

def Good (x : α) (rec : ∀ y, Lt' K y x → Option β) (o : Option β) : Prop :=
  (o = none ∧ ∀ b, Used K x rec b) ∨ (∃ b, o = some b ∧ ¬ Used K x rec b)

theorem good_ex (x : α) (rec : ∀ y, Lt' K y x → Option β) : ∃ o, Good K x rec o :=
  (K.lem (∀ b, Used K x rec b)).elim (fun h => ⟨none, Or.inl ⟨rfl, h⟩⟩)
    (fun h => dne K _ (fun hn => h (fun b => dne K _ (fun hb => hn ⟨some b, Or.inr ⟨b, rfl, hb⟩⟩))))

def step (x : α) (rec : ∀ y, Lt' K y x → Option β) : Option β := K.ch (Good K x rec) (good_ex K x rec)

def F : α → Option β := (wf K α).fix (step K)

theorem F_good (x : α) : Good K x (fun y _ => F K y) (F K (β := β) x) := by
  have e : F K (β := β) x = step K x (fun y _ => F K y) := (wf K α).fix_eq (step K) x
  rw [e]
  exact K.ch_spec _ _

theorem F_inj (x x' : α) (b : β) (h : F K x = some b) (h' : F K x' = some b) : x = x' := by
  cases le_total K x x' with
  | inl hle =>
    exact dne K _ (fun hne => by
      have hlt : Lt' K x x' := ⟨hle, fun hge => hne (le_antisymm K x x' hle hge)⟩
      rcases F_good K x' with ⟨e, _⟩ | ⟨b', e, hu⟩
      · rw [h'] at e; exact (some_ne_none e).elim
      · rw [h'] at e
        have : b = b' := Option.some.inj e
        subst this
        exact hu ⟨x, hlt, h⟩)
  | inr hle =>
    exact dne K _ (fun hne => by
      have hlt : Lt' K x' x := ⟨hle, fun hge => hne (le_antisymm K x x' hge hle)⟩
      rcases F_good K x with ⟨e, _⟩ | ⟨b', e, hu⟩
      · rw [h] at e; exact (some_ne_none e).elim
      · rw [h] at e
        have : b = b' := Option.some.inj e
        subst this
        exact hu ⟨x', hlt, h'⟩)

include K in
/-- cardinal comparability: one of the two types injects into the other -/
theorem comparable : (∃ f : α → β, Inj f) ∨ (∃ g : β → α, Inj g) :=
  (K.lem (∀ x : α, ∃ b, F K (β := β) x = some b)).elim
    (fun hall => Or.inl ⟨fun x => K.ch (fun b => F K x = some b) (hall x), fun x y e => by
      have hx := K.ch_spec (fun b => F K (β := β) x = some b) (hall x)
      have hy := K.ch_spec (fun b => F K (β := β) y = some b) (hall y)
      have e' : K.ch (fun b => F K (β := β) x = some b) (hall x) = K.ch (fun b => F K (β := β) y = some b) (hall y) := e
      rw [e'] at hx
      exact F_inj K x y _ hx hy⟩)
    (fun hn => by
      have hx0 : ∃ x0, F K (β := β) x0 = none := dne K _ (fun hno => hn (fun x =>
        match h : F K (β := β) x with
        | some b => ⟨b, rfl⟩
        | none => (hno ⟨x, h⟩).elim))
      match hx0 with
      | ⟨x0, h0⟩ =>
        have hused : ∀ b : β, Used K x0 (fun y _ => F K y) b := by
          rcases F_good K (β := β) x0 with ⟨_, hu⟩ | ⟨b, e, _⟩
          · exact hu
          · rw [h0] at e; exact (some_ne_none e.symm).elim
        refine Or.inr ⟨fun b => K.ch (fun y => F K (β := β) y = some b)
          (match hused b with | ⟨y, _, e⟩ => ⟨y, e⟩), fun b b' e => ?_⟩
        have h1 := K.ch_spec (fun y => F K (β := β) y = some b) (match hused b with | ⟨y, _, e⟩ => ⟨y, e⟩)
        have h2 := K.ch_spec (fun y => F K (β := β) y = some b') (match hused b' with | ⟨y, _, e⟩ => ⟨y, e⟩)
        have e' : K.ch (fun y => F K (β := β) y = some b) (match hused b with | ⟨y, _, e⟩ => ⟨y, e⟩) =
            K.ch (fun y => F K (β := β) y = some b') (match hused b' with | ⟨y, _, e⟩ => ⟨y, e⟩) := e
        rw [e'] at h1
        exact Option.some.inj (h1.symm.trans h2))

end Comp

end Card

end Found

#print axioms Found.Card.wf
#print axioms Found.Card.F_inj
#print axioms Found.Card.comparable
#print axioms Found.Card.some_ne_none
#print axioms Found.Card.good_ex
#print axioms Found.Card.F_good
