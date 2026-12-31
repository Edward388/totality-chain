/-
  T154. found/Presentable — locally presentable categories and Bousfield
  localization as a point, in the order-enriched case of the category
  parameter:
  * Presentability: in the power set of a type, every subset is the
    (directed) union of its finite subsets (lists) — the compact objects
    generate under filtered colimits (ℵ₀-presentable / algebraic lattice).
  * Bousfield (reflective) localization: a closure operator L
    (monotone, inflationary, idempotent); local objects are the fixed
    points, and L x is the reflection: L x ≤ y ⟺ x ≤ y for local y.
    Left exactness corresponds to L preserving meets (nuclei, T110).
  Combinatorial model categories and Dugger/Smith presentation theorems
  are cited.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Pres

universe u

/-! ## presentability: unions of finite subsets -/

def finSub {X : Type u} (A : X → Prop) (l : List X) : Prop := ∀ x, x ∈ l → A x

theorem union_of_finite {X : Type u} (A : X → Prop) (x : X) :
    A x ↔ ∃ l : List X, finSub A l ∧ x ∈ l :=
  ⟨fun h => ⟨[x], ⟨(fun y (m : y ∈ [x]) => by
      cases m with
      | head => exact h
      | tail _ m' => exact nomatch m'), List.Mem.head _⟩⟩,
   fun ⟨_, hl, m⟩ => hl x m⟩

theorem mem_app_inv {X : Type u} {x : X} : (l k : List X) → x ∈ l ++ k → x ∈ l ∨ x ∈ k
  | [], _, m => Or.inr m
  | _ :: l, k, m => by
    cases m with
    | head => exact Or.inl (.head _)
    | tail _ m' => exact (mem_app_inv l k m').elim (fun h => Or.inl (.tail _ h)) Or.inr

theorem mem_app_l {X : Type u} {x : X} : (l k : List X) → x ∈ l → x ∈ l ++ k
  | _ :: _, _, .head _ => .head _
  | _ :: l, k, .tail _ m => .tail _ (mem_app_l l k m)

theorem mem_app_r {X : Type u} {x : X} : (l k : List X) → x ∈ k → x ∈ l ++ k
  | [], _, m => m
  | _ :: l, k, m => .tail _ (mem_app_r l k m)

/-- the system of finite subsets is directed -/
theorem directed {X : Type u} (A : X → Prop) (l k : List X) (hl : finSub A l) (hk : finSub A k) :
    finSub A (l ++ k) ∧ (∀ x, x ∈ l → x ∈ l ++ k) ∧ (∀ x, x ∈ k → x ∈ l ++ k) :=
  ⟨fun x m => (mem_app_inv l k m).elim (hl x) (hk x),
   fun _ m => mem_app_l l k m, fun _ m => mem_app_r l k m⟩

/-! ## Bousfield localization as a reflection -/

structure Closure (P : Type u) (le : P → P → Prop) where
  L : P → P
  mono : ∀ {a b}, le a b → le (L a) (L b)
  infl : ∀ a, le a (L a)
  idem : ∀ a, le (L (L a)) (L a)

variable {P : Type u} {le : P → P → Prop} (trans : ∀ {a b c}, le a b → le b c → le a c)

def Local (C : Closure P le) (y : P) : Prop := le (C.L y) y

include trans in
theorem reflection (C : Closure P le) (x y : P) (hy : Local C y) : le (C.L x) y ↔ le x y :=
  ⟨fun h => trans (C.infl x) h, fun h => trans (C.mono h) hy⟩

theorem L_local (C : Closure P le) (x : P) : Local C (C.L x) := C.idem x

end Pres

end Found

#print axioms Found.Pres.union_of_finite
#print axioms Found.Pres.mem_app_inv
#print axioms Found.Pres.directed
#print axioms Found.Pres.reflection
#print axioms Found.Pres.L_local
#print axioms Found.Pres.mem_app_l
#print axioms Found.Pres.mem_app_r
