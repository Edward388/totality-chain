/-
  T106 (step 1). found/NF — Quine's NF and NFU: language and stratified
  comprehension, stated for an arbitrary structure (M, ∈) — a free parameter.

  * Formulas of set theory (∈, =, ¬, ∧, ∀ over named variables), Tarski
    satisfaction in any (M, ∈).
  * Stratification: a type assignment t with t(x)+1 = t(y) for x ∈ y and
    t(x) = t(y) for x = y.
  * NF-structure: extensionality + stratified comprehension; NFU-structure:
    atoms allowed (extensionality for sets only).
  * Consequences in every such structure: a universal set V with V ∈ V,
    complements; x ∉ x is not stratified, and comprehension for it is
    contradictory; every NF-structure is an NFU-structure.
  Models (steps 2–3) are recorded in OPEN_LEMMAS (routes tried).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace NF

universe u

inductive Fm where
  | mem : Nat → Nat → Fm
  | eq : Nat → Nat → Fm
  | neg : Fm → Fm
  | and : Fm → Fm → Fm
  | all : Nat → Fm → Fm

def Strat (t : Nat → Nat) : Fm → Prop
  | .mem i j => t j = t i + 1
  | .eq i j => t i = t j
  | .neg a => Strat t a
  | .and a b => Strat t a ∧ Strat t b
  | .all _ a => Strat t a

def Stratified (φ : Fm) : Prop := ∃ t, Strat t φ

section Sem
variable {M : Type u} (mem : M → M → Prop)

def upd (ρ : Nat → M) (n : Nat) (m : M) : Nat → M := fun k => if k = n then m else ρ k

def sat : (Nat → M) → Fm → Prop
  | ρ, .mem i j => mem (ρ i) (ρ j)
  | ρ, .eq i j => ρ i = ρ j
  | ρ, .neg a => ¬ sat ρ a
  | ρ, .and a b => sat ρ a ∧ sat ρ b
  | ρ, .all n a => ∀ m, sat (upd ρ n m) a

/-- comprehension for φ with element variable 0 -/
def Comp (φ : Fm) : Prop := ∀ ρ : Nat → M, ∃ y : M, ∀ x : M, mem x y ↔ sat mem (upd ρ 0 x) φ

end Sem

structure NFStr where
  M : Type u
  mem : M → M → Prop
  ext : ∀ a b, (∀ x, mem x a ↔ mem x b) → a = b
  comp : ∀ φ, Stratified φ → Comp mem φ

structure NFUStr where
  M : Type u
  mem : M → M → Prop
  isSet : M → Prop
  atoms_empty : ∀ a x, ¬ isSet a → ¬ mem x a
  ext : ∀ a b, isSet a → isSet b → (∀ x, mem x a ↔ mem x b) → a = b
  comp : ∀ φ, Stratified φ → ∀ ρ : Nat → M, ∃ y, isSet y ∧ ∀ x, mem x y ↔ sat mem (upd ρ 0 x) φ

/-! ## consequences -/

theorem upd_same {M : Type u} (ρ : Nat → M) (m : M) : upd ρ 0 m 0 = m := rfl

theorem upd_one {M : Type u} (ρ : Nat → M) (m : M) : upd ρ 0 m 1 = ρ 1 := rfl

/-- the universal set exists and contains itself -/
theorem univ (N : NFStr.{u}) (m : N.M) : ∃ V : N.M, (∀ x, N.mem x V) ∧ N.mem V V :=
  match N.comp (.eq 0 0) ⟨fun _ => 0, rfl⟩ (fun _ => m) with
  | ⟨V, h⟩ => ⟨V, fun x => (h x).mpr rfl, (h V).mpr rfl⟩

/-- complements exist -/
theorem compl (N : NFStr.{u}) (a : N.M) : ∃ c : N.M, ∀ x, N.mem x c ↔ ¬ N.mem x a :=
  match N.comp (.neg (.mem 0 1)) ⟨fun k => match k with | 0 => 0 | _ => 1, rfl⟩ (fun _ => a) with
  | ⟨c, h⟩ => ⟨c, fun x => h x⟩

theorem succ_ne_self : (n : Nat) → n + 1 ≠ n
  | 0 => fun e => Nat.noConfusion e
  | n + 1 => fun e => succ_ne_self n (Nat.succ.inj e)

/-- Russell's formula x ∉ x is not stratified -/
theorem russell_unstratified : ¬ Stratified (.neg (.mem 0 0)) :=
  fun ⟨t, h⟩ => succ_ne_self (t 0) h.symm

/-- comprehension for it is contradictory in any structure -/
theorem russell_comp_false {M : Type u} (mem : M → M → Prop) (m : M)
    (h : Comp mem (.neg (.mem 0 0))) : False :=
  match h (fun _ => m) with
  | ⟨y, hy⟩ =>
    have k : mem y y ↔ ¬ mem y y := hy y
    have n : ¬ mem y y := fun p => k.mp p p
    n (k.mpr n)

/-- every NF-structure is an NFU-structure (all objects are sets) -/
def toNFU (N : NFStr.{u}) : NFUStr.{u} where
  M := N.M
  mem := N.mem
  isSet _ := True
  atoms_empty _ _ h := (h trivial).elim
  ext a b _ _ h := N.ext a b h
  comp φ hφ ρ := match N.comp φ hφ ρ with
    | ⟨y, h⟩ => ⟨y, trivial, h⟩

/-- NFU also has a universal set -/
theorem nfu_univ (N : NFUStr.{u}) (m : N.M) : ∃ V : N.M, N.isSet V ∧ ∀ x, N.mem x V :=
  match N.comp (.eq 0 0) ⟨fun _ => 0, rfl⟩ (fun _ => m) with
  | ⟨V, s, h⟩ => ⟨V, s, fun x => (h x).mpr rfl⟩

end NF

end Found

#print axioms Found.NF.univ
#print axioms Found.NF.compl
#print axioms Found.NF.succ_ne_self
#print axioms Found.NF.russell_unstratified
#print axioms Found.NF.russell_comp_false
#print axioms Found.NF.toNFU
#print axioms Found.NF.nfu_univ
#print axioms Found.NF.upd_same
#print axioms Found.NF.upd_one
