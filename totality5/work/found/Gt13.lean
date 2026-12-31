/-
  T194 (classifying topos), part 13. found/Gt13 — blocks of variables:
  * after extending a valuation by a list of length n, variable i + n is the
    old variable i, and the variables below n do not depend on the old
    valuation;
  * for any target function there is a list placing its first n values in
    the newest n variables;
  * the equality block "x_i = x_{i+n} for i < n" and its forcing.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt12

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

theorem extLV_off {c : C.Ob} : (ρ : Nat → (M.P.obj c).car) → (ds : List (M.P.obj c).car) → ∀ i,
    extLV M ρ ds (i + lenG ds) = ρ i
  | _, [], _ => rfl
  | ρ, a :: ds, i => by
    show extLV M (extV M ρ a) ds ((i + lenG ds) + 1) = ρ i
    have h := extLV_off (extV M ρ a) ds (i + 1)
    rw [Nat.succ_add] at h
    exact h

theorem extLV_lt {c : C.Ob} : (ρ ρ' : Nat → (M.P.obj c).car) → (ds : List (M.P.obj c).car) → ∀ i, i < lenG ds →
    extLV M ρ ds i = extLV M ρ' ds i
  | _, _, [], _, h => (Nat.not_lt_zero _ h).elim
  | ρ, ρ', a :: ds, i, h => match Nat.decEq i (lenG ds) with
    | isTrue e => by
      show extLV M (extV M ρ a) ds i = extLV M (extV M ρ' a) ds i
      have h1 := extLV_off M (extV M ρ a) ds 0
      have h2 := extLV_off M (extV M ρ' a) ds 0
      rw [Nat.zero_add] at h1 h2
      rw [e, h1, h2]; rfl
    | isFalse ne => extLV_lt (extV M ρ a) (extV M ρ' a) ds i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne)

/-- a list placing τ 0, ..., τ (n-1) in the newest variables -/
def witL {c : C.Ob} (τ : Nat → (M.P.obj c).car) : Nat → List (M.P.obj c).car
  | 0 => []
  | n + 1 => τ n :: witL τ n

theorem len_witL {c : C.Ob} (τ : Nat → (M.P.obj c).car) : (n : Nat) → lenG (witL M τ n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_witL τ n)

theorem witL_val {c : C.Ob} (τ : Nat → (M.P.obj c).car) : (n : Nat) → ∀ (β : Nat → (M.P.obj c).car) i, i < n →
    extLV M β (witL M τ n) i = τ i
  | 0, _, _, h => (Nat.not_lt_zero _ h).elim
  | n + 1, β, i, h => match Nat.decEq i n with
    | isTrue e => by
      show extLV M (extV M β (τ n)) (witL M τ n) i = τ i
      have h1 := extLV_off M (extV M β (τ n)) (witL M τ n) 0
      rw [Nat.zero_add, len_witL] at h1
      rw [e, h1]; rfl
    | isFalse ne => by
      show extLV M (extV M β (τ n)) (witL M τ n) i = τ i
      exact witL_val τ n _ i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne)

/-- finite conjunction of geometric formulas -/
def conjG : List GFm → GFm
  | [] => .top
  | a :: l => .conj a (conjG l)

theorem force_conjG {c : C.Ob} (ρ : Nat → (M.P.obj c).car) : (l : List GFm) →
    (force J M c ρ (conjG l) ↔ ∀ x, x ∈ l → force J M c ρ x)
  | [] => ⟨(fun _ _ m => nomatch m), (fun _ => trivial)⟩
  | a :: l => ⟨fun ⟨h1, h2⟩ x m => by
      cases m with
      | head => exact h1
      | tail _ m' => exact (force_conjG ρ l).1 h2 x m',
    fun h => ⟨h a (.head _), (force_conjG ρ l).2 (fun x m => h x (.tail _ m))⟩⟩

def rangeG : Nat → List Nat
  | 0 => []
  | k + 1 => k :: rangeG k

theorem mem_rangeG : (k : Nat) → ∀ i, i ∈ rangeG k → i < k
  | 0, _, h => nomatch h
  | k + 1, i, h => by
    cases h with
    | head => exact Nat.lt_succ_self k
    | tail _ h' => exact Nat.lt_succ_of_lt (mem_rangeG k i h')

theorem rangeG_mem : (k : Nat) → ∀ i, i < k → i ∈ rangeG k
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, i, h => match Nat.decEq i k with
    | isTrue e => by rw [e]; exact .head _
    | isFalse ne => .tail _ (rangeG_mem k i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne))

/-- x_i = x_{i+n} for i < n -/
def eqBlock (n : Nat) : GFm := conjG (lmapG (fun i => GFm.eq i (i + n)) (rangeG n))

theorem mem_lmapG {X Y : Type} {f : X → Y} {y : Y} : (l : List X) → y ∈ lmapG f l → ∃ x, x ∈ l ∧ y = f x
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ m => match mem_lmapG l m with | ⟨x', hx, e⟩ => exact ⟨x', .tail _ hx, e⟩

theorem lmapG_mem {X Y : Type} (f : X → Y) {x : X} : (l : List X) → x ∈ l → f x ∈ lmapG f l
  | _ :: _, .head _ => .head _
  | _ :: l, .tail _ m => .tail _ (lmapG_mem f l m)

theorem force_eqBlock {c : C.Ob} (n : Nat) (ρ : Nat → (M.P.obj c).car) :
    force J M c ρ (eqBlock n) ↔ ∀ i, i < n → (M.P.obj c).eqv (ρ i) (ρ (i + n)) :=
  (force_conjG J M ρ _).trans ⟨fun h i hi => h _ (lmapG_mem _ _ (rangeG_mem n i hi)),
    fun h x hx => match mem_lmapG _ hx with
      | ⟨i, hi, e⟩ => by rw [e]; exact h i (mem_rangeG n i hi)⟩

end Gt

end Found

#print axioms Found.Gt.extLV_off
#print axioms Found.Gt.extLV_lt
#print axioms Found.Gt.witL_val
#print axioms Found.Gt.force_conjG
#print axioms Found.Gt.force_eqBlock
#print axioms Found.Gt.len_witL
#print axioms Found.Gt.mem_rangeG
#print axioms Found.Gt.rangeG_mem
#print axioms Found.Gt.mem_lmapG
#print axioms Found.Gt.lmapG_mem
