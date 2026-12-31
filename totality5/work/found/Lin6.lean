/-
  T190 (Lindström), part 6. found/Lin6 — the first-order sentence θ_τ that
  says, in a combined structure with symbols PA (1), PB (2), levels U (3),
  predecessor Pre (4), codes Pc (5), level of a code Lev (6), graph G (7),
  a constant Cst (8): every level has a code; codes extend forth and back
  from a level to its predecessor; codes are injective partial maps from
  PA to PB preserving every τ-relation (copied as 2r+12 on the PA side and
  2r+13 on the PB side); Pre is functional, Cst has at most one element, PA
  and PB are nonempty. The chain sentences Ch k say that the constant has
  k predecessors below it. All are first-order sentences.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Lin5
import found.NbgZ5

namespace Found

namespace Lind

open FO FOCT NBGc

def cA (r : Nat) : Nat := 2 * r + 12
def cB (r : Nat) : Nat := 2 * r + 13

def m1 (r a : Nat) : Fm := .atom r [a]
def m2 (r a b : Nat) : Fm := .atom r [a, b]

def T1 : Fm := .all (.imp (m1 3 0) (.ex (.conj (m1 5 0) (m2 6 0 1))))
def extF : Fm := .all (.all (.imp (.atom 7 [6, 1, 0]) (.atom 7 [2, 1, 0])))
def T2 : Fm := .all (.all (.all (.imp (.conj (m2 6 2 1) (m2 4 0 1)) (.all (.imp (m1 1 0)
  (.ex (.conj (m2 6 0 2) (.conj extF (.ex (.conj (m1 2 0) (.atom 7 [1, 2, 0])))))))))))
def T3 : Fm := .all (.all (.all (.imp (.conj (m2 6 2 1) (m2 4 0 1)) (.all (.imp (m1 2 0)
  (.ex (.conj (m2 6 0 2) (.conj extF (.ex (.conj (m1 1 0) (.atom 7 [1, 0, 2])))))))))))
def T4 : Fm := .all (.all (.all (.all (.all (.imp (.conj (.atom 7 [4, 3, 2]) (.atom 7 [4, 1, 0]))
  (iffF (m2 0 3 1) (m2 0 2 0)))))))
def T6 : Fm := .all (.all (.all (.imp (.atom 7 [2, 1, 0]) (.conj (m1 1 1) (m1 2 0)))))
def T8 : Fm := .all (.all (.all (.imp (.conj (m2 4 1 2) (m2 4 0 2)) (m2 0 1 0))))
def T9 : Fm := .all (.all (.imp (.conj (m1 8 1) (m1 8 0)) (m2 0 1 0)))
def NA : Fm := .ex (m1 1 0)
def NB : Fm := .ex (m1 2 0)

def chainF : Nat → Fm
  | 0 => topF
  | k + 1 => .ex (.conj (m2 4 0 1) (.conj (m1 3 0) (chainF k)))

def Ch (k : Nat) : Fm := .ex (.conj (m1 8 0) (.conj (m1 3 0) (chainF k)))

def theta (τ : List (Nat × Nat)) : Fm :=
  conjL ([T1, T2, T3, T4, T6, T8, T9, NA, NB] ++ lmap (fun q => presF 7 (cA q.1) (cB q.1) q.2) τ)

/-! ## closedness -/

theorem fv_mono : (φ : Fm) → {k j : Nat} → k ≤ j → FV k φ → FV j φ
  | .atom _ l, _, _, h, f => by
    show AllLt _ l
    exact allLt_mono l h f
  | .bot, _, _, _, _ => trivial
  | .conj a b, _, _, h, f => ⟨fv_mono a h f.1, fv_mono b h f.2⟩
  | .disj a b, _, _, h, f => ⟨fv_mono a h f.1, fv_mono b h f.2⟩
  | .imp a b, _, _, h, f => ⟨fv_mono a h f.1, fv_mono b h f.2⟩
  | .all a, _, _, h, f => fv_mono a (Nat.succ_le_succ h) f
  | .ex a, _, _, h, f => fv_mono a (Nat.succ_le_succ h) f
where
  allLt_mono : (l : List Nat) → {k j : Nat} → k ≤ j → AllLt k l → AllLt j l
    | [], _, _, _, _ => trivial
    | _ :: l, _, _, h, f => ⟨Nat.lt_of_lt_of_le f.1 h, allLt_mono l h f.2⟩

theorem fv_allN : (m k : Nat) → (φ : Fm) → FV (k + m) φ → FV k (allN m φ)
  | 0, _, _, h => h
  | m + 1, k, φ, h => by
    show FV (k + 1) (allN m φ)
    apply fv_allN m (k + 1) φ
    rw [Nat.succ_add]
    exact h

theorem fv_conjL : (l : List Fm) → (k : Nat) → (∀ x, x ∈ l → FV k x) → FV k (conjL l)
  | [], _, _ => ⟨trivial, trivial⟩
  | a :: l, k, h => ⟨h a (.head _), fv_conjL l k (fun x m => h x (.tail _ m))⟩

theorem allLt_idx : (m j : Nat) → m ≤ j → AllLt j (idxL m)
  | 0, _, _ => trivial
  | m + 1, j, h => ⟨h, allLt_idx m j (Nat.le_of_succ_le h)⟩

theorem allLt_shift (s : Nat) : (l : List Nat) → (j : Nat) → AllLt j l → AllLt (j + s) (shiftL s l)
  | [], _, _ => trivial
  | _ :: l, j, h => ⟨Nat.add_lt_add_right h.1 s, allLt_shift s l j h.2⟩

theorem fv_presF (gS c1 c2 m : Nat) : FV 0 (presF gS c1 c2 m) := by
  show FV 1 (allN m (allN m _))
  apply fv_allN m 1
  apply fv_allN m (1 + m)
  refine ⟨fv_conjL _ _ (fun x hx => ?_), ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · match mem_lmap _ hx with
    | ⟨i, hi, e⟩ =>
      rw [e]
      have hi' := mem_range m i hi
      refine ⟨?_, ?_, ?_, trivial⟩
      · show m + m < 1 + m + m
        rw [Nat.add_comm 1 m, Nat.add_right_comm m 1 m]
        exact Nat.lt_succ_self _
      · show i + m < 1 + m + m
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi' m) (Nat.add_le_add_right (Nat.le_add_left m 1) m)
      · show i < 1 + m + m
        exact Nat.lt_of_lt_of_le hi' (Nat.le_trans (Nat.le_add_left m 1) (Nat.le_add_right _ _))
  · show AllLt (1 + m + m) (shiftL m (idxL m))
    have h := allLt_shift m (idxL m) m (allLt_idx m m (Nat.le_refl m))
    exact fv_mono.allLt_mono _ (by rw [Nat.add_assoc 1 m m, Nat.add_comm 1 (m + m)]; exact Nat.le_succ _) h
  · show AllLt (1 + m + m) (idxL m)
    exact allLt_idx m _ (Nat.le_trans (Nat.le_add_left m 1) (Nat.le_add_right _ _))
  · show AllLt (1 + m + m) (idxL m)
    exact allLt_idx m _ (Nat.le_trans (Nat.le_add_left m 1) (Nat.le_add_right _ _))
  · show AllLt (1 + m + m) (shiftL m (idxL m))
    have h := allLt_shift m (idxL m) m (allLt_idx m m (Nat.le_refl m))
    exact fv_mono.allLt_mono _ (by rw [Nat.add_assoc 1 m m, Nat.add_comm 1 (m + m)]; exact Nat.le_succ _) h

theorem fv_theta (τ : List (Nat × Nat)) : FV 0 (theta τ) :=
  fv_conjL _ 0 (fun x hx => (mem_appL _ _ hx).elim
    (fun h => by
      have h1 := fvB_ok 0 T1 rfl
      have h2 := fvB_ok 0 T2 rfl
      have h3 := fvB_ok 0 T3 rfl
      have h4 := fvB_ok 0 T4 rfl
      have h6 := fvB_ok 0 T6 rfl
      have h8 := fvB_ok 0 T8 rfl
      have h9 := fvB_ok 0 T9 rfl
      have ha := fvB_ok 0 NA rfl
      have hb := fvB_ok 0 NB rfl
      cases h with
      | head => exact h1
      | tail _ h => cases h with
        | head => exact h2
        | tail _ h => cases h with
          | head => exact h3
          | tail _ h => cases h with
            | head => exact h4
            | tail _ h => cases h with
              | head => exact h6
              | tail _ h => cases h with
                | head => exact h8
                | tail _ h => cases h with
                  | head => exact h9
                  | tail _ h => cases h with
                    | head => exact ha
                    | tail _ h => cases h with
                      | head => exact hb
                      | tail _ h => exact nomatch h)
    (fun h => match mem_lmap _ h with
      | ⟨q, _, e⟩ => by rw [e]; exact fv_presF 7 _ _ _))

theorem fv_chain : (k : Nat) → FV 1 (chainF k)
  | 0 => ⟨trivial, trivial⟩
  | k + 1 => ⟨⟨Nat.zero_lt_succ 1, Nat.lt_succ_self 1, trivial⟩, ⟨Nat.zero_lt_succ 1, trivial⟩,
      fv_mono (chainF k) (Nat.le_succ 1) (fv_chain k)⟩

theorem fv_Ch (k : Nat) : FV 0 (Ch k) := ⟨⟨Nat.zero_lt_succ _, trivial⟩, ⟨Nat.zero_lt_succ _, trivial⟩, fv_chain k⟩

end Lind

end Found

#print axioms Found.Lind.fv_presF
#print axioms Found.Lind.fv_theta
#print axioms Found.Lind.fv_Ch
#print axioms Found.Lind.fv_mono
#print axioms Found.Lind.fv_allN
#print axioms Found.Lind.fv_conjL
#print axioms Found.Lind.allLt_idx
#print axioms Found.Lind.allLt_shift
#print axioms Found.Lind.fv_chain
