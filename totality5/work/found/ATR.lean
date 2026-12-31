/-
  T84, the classes ATR₀ and Π¹₁-CA₀. found/ATR — further comprehension
  values on ω-models (ℕ, D) (found/SecondOrder):
  * Π¹₁ predicates over D in normal form ∀X ∈ D ∃m R(X, n, m) with R
    decidable; Π¹₁-comprehension for D; it implies Σ⁰₁-comprehension
    (ACA direction) as soon as D is inhabited;
  * arithmetical transfinite recursion along a well-founded relation:
    for every operator Θ in a class C, a hierarchy H with
    H_a = Θ(H restricted below a), stored in D2 (binary relations in the
    model); ATR for C implies comprehension for every predicate obtained
    by Θ ∈ C from the empty hierarchy;
  * the full ω-model satisfies Π¹₁-CA and ATR for every class C (the
    hierarchy built by well-founded recursion), and hierarchies are unique
    up to pointwise equivalence (well-founded induction).

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: D ⊆ (ℕ → Prop) (Prop-valued predicates).
-/
import found.SecondOrder

namespace Found

namespace ATR

open RM

/-- Π¹₁ over D, normal form ∀ X ∈ D, ∃ m, R X n m with R decidable -/
def Pi11 (D : (Nat → Prop) → Prop) (P : Nat → Prop) : Prop :=
  ∃ R : (Nat → Prop) → Nat → Nat → Prop, (∀ X n m, R X n m ∨ ¬ R X n m) ∧
    ∀ n, P n ↔ ∀ X, D X → ∃ m, R X n m

def Pi11CA (D : (Nat → Prop) → Prop) : Prop := Comp (Pi11 D) D

/-- every Σ⁰₁ predicate is Π¹₁ over an inhabited D -/
theorem sigma1_pi11 (D : (Nat → Prop) → Prop) (X0 : Nat → Prop) (h0 : D X0) (P : Nat → Prop) (hP : Sigma1 P) :
    Pi11 D P :=
  match hP with
  | ⟨Q, dq, e⟩ => ⟨fun _ n m => Q n m, fun _ n m => dq n m, fun n =>
      ⟨fun p _ _ => (e n).1 p, fun k => (e n).2 (k X0 h0)⟩⟩

/-- Π¹₁-CA ⇒ Σ⁰₁-CA (ACA direction) on inhabited models -/
theorem pi11_aca (D : (Nat → Prop) → Prop) (X0 : Nat → Prop) (h0 : D X0) (h : Pi11CA D) : Comp Sigma1 D :=
  fun P hP => h P (sigma1_pi11 D X0 h0 P hP)

theorem full_pi11 : Pi11CA (fun _ => True) := fun P _ => ⟨P, trivial, fun _ => Iff.rfl⟩

/-! ## arithmetical transfinite recursion -/

/-- an operator respects pointwise equivalence -/
def Resp (Θ : (Nat → Nat → Prop) → Nat → Prop) : Prop :=
  ∀ H H' : Nat → Nat → Prop, (∀ b m, H b m ↔ H' b m) → ∀ n, Θ H n ↔ Θ H' n

/-- H is a Θ-hierarchy along lt -/
def Hier (lt : Nat → Nat → Prop) (Θ : (Nat → Nat → Prop) → Nat → Prop) (H : Nat → Nat → Prop) : Prop :=
  ∀ a n, H a n ↔ Θ (fun b m => lt b a ∧ H b m) n

/-- ATR for a class C of operators in a model with sets of pairs D2 -/
def ATRc (C : ((Nat → Nat → Prop) → Nat → Prop) → Prop) (D2 : (Nat → Nat → Prop) → Prop) : Prop :=
  ∀ lt : Nat → Nat → Prop, WellFounded lt → ∀ Θ, C Θ → Resp Θ → ∃ H, D2 H ∧ Hier lt Θ H

/-- the hierarchy by well-founded recursion -/
def hstep (Θ : (Nat → Nat → Prop) → Nat → Prop) (lt : Nat → Nat → Prop) (a : Nat)
    (rec : ∀ b, lt b a → Nat → Prop) : Nat → Prop :=
  Θ (fun b m => ∃ h : lt b a, rec b h m)

def hier (lt : Nat → Nat → Prop) (w : WellFounded lt) (Θ : (Nat → Nat → Prop) → Nat → Prop) : Nat → Nat → Prop :=
  w.fix (hstep Θ lt)

theorem hier_spec (lt : Nat → Nat → Prop) (w : WellFounded lt) (Θ : (Nat → Nat → Prop) → Nat → Prop) (hΘ : Resp Θ) :
    Hier lt Θ (hier lt w Θ) := fun a n => by
  have e : hier lt w Θ a = hstep Θ lt a (fun b _ => hier lt w Θ b) := w.fix_eq (hstep Θ lt) a
  rw [e]
  exact hΘ _ _ (fun _ _ => ⟨fun ⟨h, x⟩ => ⟨h, x⟩, fun ⟨h, x⟩ => ⟨h, x⟩⟩) n

/-- the full ω-model satisfies ATR for every class of operators -/
theorem full_atr (C : ((Nat → Nat → Prop) → Nat → Prop) → Prop) : ATRc C (fun _ => True) :=
  fun lt w Θ _ hΘ => ⟨hier lt w Θ, trivial, hier_spec lt w Θ hΘ⟩

/-- hierarchies are unique up to pointwise equivalence -/
theorem hier_unique (lt : Nat → Nat → Prop) (w : WellFounded lt) (Θ : (Nat → Nat → Prop) → Nat → Prop) (hΘ : Resp Θ)
    (H H' : Nat → Nat → Prop) (h : Hier lt Θ H) (h' : Hier lt Θ H') : ∀ a n, H a n ↔ H' a n := by
  intro a
  induction w.apply a with
  | intro a _ ih =>
    intro n
    have e := hΘ (fun b m => lt b a ∧ H b m) (fun b m => lt b a ∧ H' b m)
      (fun b m => ⟨fun ⟨l, x⟩ => ⟨l, (ih b l m).1 x⟩, fun ⟨l, x⟩ => ⟨l, (ih b l m).2 x⟩⟩) n
    exact ⟨fun x => (h' a n).2 (e.1 ((h a n).1 x)), fun x => (h a n).2 (e.2 ((h' a n).1 x))⟩

/-- the empty relation is well-founded -/
theorem wf_empty : WellFounded (fun _ _ : Nat => False) := ⟨fun a => ⟨a, fun _ f => f.elim⟩⟩

/-- ATR for C gives comprehension (inside D2) for every Θ ∈ C applied to the empty hierarchy -/
theorem atr_comp (C : ((Nat → Nat → Prop) → Nat → Prop) → Prop) (D2 : (Nat → Nat → Prop) → Prop) (h : ATRc C D2)
    (Θ : (Nat → Nat → Prop) → Nat → Prop) (hC : C Θ) (hΘ : Resp Θ) :
    ∃ H, D2 H ∧ ∀ n, H 0 n ↔ Θ (fun _ _ => False) n :=
  match h _ wf_empty Θ hC hΘ with
  | ⟨H, d, hh⟩ => ⟨H, d, fun n => (hh 0 n).trans (hΘ _ _ (fun _ _ => ⟨fun x => x.1, fun x => x.elim⟩) n)⟩

/-- ATR on a model whose D2 is the full relations of D: the chain ATR ⇒ arithmetical comprehension
    for operators ignoring the hierarchy -/
theorem atr_aca (D2 : (Nat → Nat → Prop) → Prop) (h : ATRc (fun _ => True) D2) (P : Nat → Prop) :
    ∃ H, D2 H ∧ ∀ n, H 0 n ↔ P n :=
  atr_comp _ D2 h (fun _ => P) trivial (fun _ _ _ _ => Iff.rfl)

end ATR

end Found

#print axioms Found.ATR.sigma1_pi11
#print axioms Found.ATR.pi11_aca
#print axioms Found.ATR.full_pi11
#print axioms Found.ATR.hier_spec
#print axioms Found.ATR.full_atr
#print axioms Found.ATR.hier_unique
#print axioms Found.ATR.atr_comp
#print axioms Found.ATR.atr_aca
#print axioms Found.ATR.wf_empty
