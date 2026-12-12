/-
  T88. found/IZF — IZF / CZF as a point: Aczel's tree universe V (T109)
  with bisimilarity as equality (no quotient).

  Axioms verified in V (each as an iff specification up to ≈):
    empty set, pairing, union, full separation (for ≈-respecting predicates),
    power set, infinity (ω with ∅ and successor), collection in Σ-form,
    ∈-induction and extensionality (reused from T109).
  Power set and full separation use that Prop is impredicative (CIC);
  without it one gets CZF's subset collection / bounded separation (known,
  Aczel) — drawn as the line IZF → CZF.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (power set: a.I → Prop : Type; separation).
-/
import found.Mostowski


universe u

namespace Found

namespace IZF

open WF

def empty : V.{u} := .sup PEmpty.{u + 1} (fun e => nomatch e)

theorem empty_spec (x : V.{u}) : ¬ Mem x empty := fun ⟨j, _⟩ => nomatch j

def pair (a b : V.{u}) : V.{u} := .sup (ULift.{u} Bool) (fun t => match t.down with | true => a | false => b)

theorem pair_spec (a b x : V.{u}) : Mem x (pair a b) ↔ Eq' x a ∨ Eq' x b :=
  ⟨fun ⟨t, e⟩ => match t, e with
     | ⟨true⟩, e => Or.inl e
     | ⟨false⟩, e => Or.inr e,
   fun h => h.elim (fun e => ⟨⟨true⟩, e⟩) (fun e => ⟨⟨false⟩, e⟩)⟩

def union (a : V.{u}) : V.{u} := .sup ((i : a.I) × (a.f i).I) (fun p => (a.f p.1).f p.2)

theorem union_spec (a x : V.{u}) : Mem x (union a) ↔ ∃ y : V.{u}, Mem y a ∧ Mem x y :=
  ⟨fun ⟨⟨i, k⟩, e⟩ => ⟨a.f i, ⟨i, eq_refl _⟩, ⟨k, e⟩⟩,
   fun ⟨_, ⟨i, ey⟩, m⟩ => match mem_resp_right m ey with
     | ⟨k, e⟩ => ⟨⟨i, k⟩, e⟩⟩

def Resp (φ : V.{u} → Prop) : Prop := ∀ x y, Eq' x y → φ x → φ y

def sep (a : V.{u}) (φ : V.{u} → Prop) : V.{u} := .sup {i : a.I // φ (a.f i)} (fun p => a.f p.val)

theorem sep_spec (a : V.{u}) (φ : V.{u} → Prop) (hφ : Resp φ) (x : V.{u}) :
    Mem x (sep a φ) ↔ Mem x a ∧ φ x :=
  ⟨fun ⟨⟨i, h⟩, e⟩ => ⟨⟨i, e⟩, hφ _ _ (eq_symm _ _ e) h⟩,
   fun ⟨⟨i, e⟩, h⟩ => ⟨⟨i, hφ _ _ e h⟩, e⟩⟩

def power (a : V.{u}) : V.{u} := .sup (a.I → Prop) (fun P => .sup {i : a.I // P i} (fun p => a.f p.val))

theorem power_spec (a x : V.{u}) : Mem x (power a) ↔ ∀ z : V.{u}, Mem z x → Mem z a := by
  constructor
  · intro ⟨P, e⟩ z m
    match mem_resp_right m e with
    | ⟨⟨i, _⟩, e'⟩ => exact ⟨i, e'⟩
  · intro h
    refine ⟨fun i => Mem (a.f i) x, ?_⟩
    match x, h with
    | .sup J g, h =>
      exact ⟨fun j => match h (g j) ⟨j, eq_refl _⟩ with
               | ⟨i, e⟩ => ⟨⟨i, mem_resp_left e ⟨j, eq_refl _⟩⟩, e⟩,
             fun ⟨i, ⟨j, e⟩⟩ => ⟨j, eq_symm _ _ e⟩⟩

def succ (x : V.{u}) : V.{u} := .sup (Option x.I) (fun o => match o with | none => x | some i => x.f i)

theorem succ_resp : (x y : V.{u}) → Eq' x y → Eq' (succ x) (succ y)
  | .sup _ _, .sup _ _, ⟨e1, e2⟩ =>
    ⟨fun o => match o with
       | none => ⟨none, ⟨e1, e2⟩⟩
       | some i => match e1 i with | ⟨j, e⟩ => ⟨some j, e⟩,
     fun o => match o with
       | none => ⟨none, ⟨e1, e2⟩⟩
       | some j => match e2 j with | ⟨i, e⟩ => ⟨some i, e⟩⟩

def natV : Nat → V.{u}
  | 0 => empty
  | n + 1 => succ (natV n)

def omega : V.{u} := .sup (ULift.{u} Nat) (fun n => natV n.down)

theorem infinity : Mem empty omega ∧ ∀ x : V.{u}, Mem x omega → Mem (succ x) omega :=
  ⟨⟨⟨Nat.zero⟩, eq_refl _⟩, fun _ ⟨n, e⟩ => ⟨⟨Nat.succ n.down⟩, succ_resp _ _ e⟩⟩

/-- collection, Σ-form: a chosen witness for each index -/
theorem collection (a : V.{u}) (φ : V.{u} → V.{u} → Prop) (hφ : ∀ x x' y, Eq' x x' → φ x y → φ x' y)
    (h : (i : a.I) → {y : V.{u} // φ (a.f i) y}) :
    ∃ b : V.{u}, ∀ x : V.{u}, Mem x a → ∃ y : V.{u}, Mem y b ∧ φ x y :=
  ⟨.sup a.I (fun i => (h i).val), fun _ ⟨i, e⟩ =>
    ⟨(h i).val, ⟨i, eq_refl _⟩, hφ _ _ _ (eq_symm _ _ e) (h i).property⟩⟩

/-- ∈-induction and extensionality are T109's (reused) -/
theorem ext_reused (x y : V.{u}) (h : ∀ z : V.{u}, Mem z x ↔ Mem z y) : Eq' x y := extensionality x y h

end IZF

end Found

#print axioms Found.IZF.empty_spec
#print axioms Found.IZF.pair_spec
#print axioms Found.IZF.union_spec
#print axioms Found.IZF.sep_spec
#print axioms Found.IZF.power_spec
#print axioms Found.IZF.succ_resp
#print axioms Found.IZF.infinity
#print axioms Found.IZF.collection
#print axioms Found.IZF.ext_reused
