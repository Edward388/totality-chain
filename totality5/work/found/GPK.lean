/-
  T164. found/GPK — positive set theory as a point: comprehension for
  positive formulas (no negation, no implication) on a structure (M, ∈),
  the same free parameter as NF (T106).
  * Positive formulas: ∈, =, ∧, ∨, ∀, ∃.
  * Consequences: a universal set with V ∈ V, binary unions and
    intersections; Russell's formula is not positive (and its comprehension
    is contradictory, T106 reused).
  Models of GPK⁺ (Esser, topological) are cited.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NF

namespace Found

namespace GPK

universe u

inductive PF where
  | mem : Nat → Nat → PF
  | eq : Nat → Nat → PF
  | and : PF → PF → PF
  | or : PF → PF → PF
  | all : Nat → PF → PF
  | ex : Nat → PF → PF

variable {M : Type u} (mem : M → M → Prop)

def sat : (Nat → M) → PF → Prop
  | ρ, .mem i j => mem (ρ i) (ρ j)
  | ρ, .eq i j => ρ i = ρ j
  | ρ, .and a b => sat ρ a ∧ sat ρ b
  | ρ, .or a b => sat ρ a ∨ sat ρ b
  | ρ, .all n a => ∀ m, sat (NF.upd ρ n m) a
  | ρ, .ex n a => ∃ m, sat (NF.upd ρ n m) a

def PosComp : Prop := ∀ φ : PF, ∀ ρ : Nat → M, ∃ y, ∀ x, mem x y ↔ sat mem (NF.upd ρ 0 x) φ

variable {mem}

theorem univ (h : PosComp mem) (m : M) : ∃ V, (∀ x, mem x V) ∧ mem V V :=
  match h (.eq 0 0) (fun _ => m) with
  | ⟨V, hV⟩ => ⟨V, fun x => (hV x).mpr rfl, (hV V).mpr rfl⟩

theorem union (h : PosComp mem) (a b : M) : ∃ c, ∀ x, mem x c ↔ mem x a ∨ mem x b :=
  match h (.or (.mem 0 1) (.mem 0 2)) (fun k => match k with | 1 => a | _ => b) with
  | ⟨c, hc⟩ => ⟨c, hc⟩

theorem inter (h : PosComp mem) (a b : M) : ∃ c, ∀ x, mem x c ↔ mem x a ∧ mem x b :=
  match h (.and (.mem 0 1) (.mem 0 2)) (fun k => match k with | 1 => a | _ => b) with
  | ⟨c, hc⟩ => ⟨c, hc⟩

end GPK

end Found

#print axioms Found.GPK.univ
#print axioms Found.GPK.union
#print axioms Found.GPK.inter
