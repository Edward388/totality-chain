/-
  T185 (Fagin: NP = ESO), part 11. found/Fg11 — finite disjunctions and
  conjunctions of definable predicates; the variable index lists of the
  last d-tuple (rangeG d) and the one before (shifted by d), read back as
  the pushed tuples.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg10

namespace Found

namespace Fg

open Gt

/-- ⋁_{a < k} P a -/
theorem defF_bigOr {P : Nat → FStr → (Nat → Nat) → Prop} (hP : ∀ a, DefF (P a)) :
    (k : Nat) → DefF (fun A v => ∃ a, a < k ∧ P a A v)
  | 0 => defF_congr (fun _ _ => ⟨fun h => h.elim, fun ⟨a, ha, _⟩ => absurd ha (Nat.not_lt_zero a)⟩) defF_false
  | k + 1 => defF_congr (fun _ _ => ⟨fun h => h.elim (fun ⟨a, ha, h⟩ => ⟨a, Nat.lt_succ_of_lt ha, h⟩)
        (fun h => ⟨k, Nat.lt_succ_self k, h⟩),
      fun ⟨a, ha, h⟩ => match Nat.decEq a k with
        | isTrue e => .inr (e ▸ h)
        | isFalse ne => .inl ⟨a, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ha) ne, h⟩⟩)
      (defF_or (defF_bigOr hP k) (hP k))

/-- ⋀_{a < k} P a -/
theorem defF_bigAnd {P : Nat → FStr → (Nat → Nat) → Prop} (hP : ∀ a, DefF (P a)) :
    (k : Nat) → DefF (fun A v => ∀ a, a < k → P a A v)
  | 0 => defF_congr (fun _ _ => ⟨fun _ a ha => absurd ha (Nat.not_lt_zero a), fun _ => trivial⟩) defF_true
  | k + 1 => defF_congr (fun _ _ => ⟨fun ⟨h1, h2⟩ a ha => match Nat.decEq a k with
        | isTrue e => e ▸ h2
        | isFalse ne => h1 a (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ha) ne),
      fun h => ⟨fun a ha => h a (Nat.lt_succ_of_lt ha), h k (Nat.lt_succ_self k)⟩⟩)
      (defF_and (defF_bigAnd hP k) (hP k))

/-- ⋁ over the members of a list -/
theorem defF_listOr {X : Type} {P : X → FStr → (Nat → Nat) → Prop} (hP : ∀ x, DefF (P x)) :
    (l : List X) → DefF (fun A v => ∃ x, x ∈ l ∧ P x A v)
  | [] => defF_congr (fun _ _ => ⟨fun h => h.elim, fun ⟨_, hx, _⟩ => nomatch hx⟩) defF_false
  | x :: l => defF_congr (fun A v => ⟨fun h => h.elim (fun h => ⟨x, .head _, h⟩)
        (fun ⟨y, hy, h⟩ => ⟨y, .tail _ hy, h⟩),
      fun ⟨y, hy, h⟩ => by
        cases hy with
        | head => exact .inl h
        | tail _ hy' => exact .inr ⟨y, hy', h⟩⟩)
      (defF_or (hP x) (defF_listOr hP l))

/-- the variables of the tuple pushed before the last d-tuple -/
def prevIdx (d : Nat) : List Nat := lmapG (· + d) (rangeG d)

theorem extW_prev (v : Nat → Nat) (ts ss : List Nat) (hs : lenG ss = lenG ts) :
    lmapG (extW (extW v ts) ss) (prevIdx (lenG ts)) = ts := by
  show lmapG (extW (extW v ts) ss) (lmapG (· + lenG ts) (rangeG (lenG ts))) = ts
  rw [lmap_lmap]
  have e : ∀ k, extW (extW v ts) ss (k + lenG ts) = extW v ts k := fun k => by
    have q := extW_off (extW v ts) ss k
    rw [hs] at q
    exact q
  rw [lmapG_congr (f := fun k => extW (extW v ts) ss (k + lenG ts)) (g := extW v ts) _ (fun k _ => e k)]
  exact extW_range v ts

end Fg

end Found

#print axioms Found.Fg.defF_bigOr
#print axioms Found.Fg.defF_bigAnd
#print axioms Found.Fg.defF_listOr
#print axioms Found.Fg.extW_prev
