/-
  lang/OneHotIdx — T49 (O3'): **a one-hot coefficient list has one ±1 entry at some index j, zeros elsewhere**.
  For the list (L m).map f (L m = allZ m (m + 1), built by appending):
    map_app, map_map      list map facts (by hand)
    zeros_app, onehot_app  Zeros / OneHot of l ++ [x]
    lt_succ_cases         i < k + 1 ⇒ i < k ∨ i = k
    onehot_idx            OneHot ((allZ k).map f) ⇒ f(j) = ±1 for one j < k, f(i) = 0 for the other i < k
    onehot_L              OneHot ((L m).map f) ⇒ ∃ j, f j = ±1 ∧ ∀ b ≠ j, f b = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.UnitCirc2
import lang.GroupRing

namespace OneHotIdx

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing UnitCirc2

theorem map_app {A B : Type} (f : A → B) (x : A) : ∀ l : List A, (l ++ [x]).map f = l.map f ++ [f x]
  | [] => rfl
  | y :: l => congrArg (List.cons (f y)) (map_app f x l)

theorem map_map {A B C : Type} (g : A → B) (h : B → C) : ∀ l : List A, (l.map g).map h = l.map (fun a => h (g a))
  | [] => rfl
  | y :: l => congrArg (List.cons (h (g y))) (map_map g h l)

theorem zeros_app (x : Int) : ∀ l : List Int, Zeros (l ++ [x]) → Zeros l ∧ x = 0
  | [], h => And.intro True.intro (And.left h)
  | _ :: l, h => And.intro (And.intro (And.left h) (zeros_app x l (And.right h)).1) (zeros_app x l (And.right h)).2

theorem onehot_app (x : Int) : ∀ l : List Int, OneHot (l ++ [x]) →
    (OneHot l ∧ x = 0) ∨ (Zeros l ∧ (x = 1 ∨ x = -1))
  | [], h => by
    cases h with
    | inl h1 => exact Or.inr ⟨True.intro, h1.1⟩
    | inr h2 => exact (h2.2 : False).elim
  | y :: l, h => by
    cases h with
    | inl h1 =>
      obtain ⟨hz, hx⟩ := zeros_app x l h1.2
      exact Or.inl ⟨Or.inl ⟨h1.1, hz⟩, hx⟩
    | inr h2 =>
      cases onehot_app x l h2.2 with
      | inl h3 => exact Or.inl ⟨Or.inr ⟨h2.1, h3.1⟩, h3.2⟩
      | inr h4 => exact Or.inr ⟨And.intro h2.1 h4.1, h4.2⟩

theorem lt_succ_cases : ∀ i k : Nat, i < k + 1 → i < k ∨ i = k
  | 0, 0, _ => Or.inr rfl
  | 0, _ + 1, _ => Or.inl (Nat.zero_lt_succ _)
  | _ + 1, 0, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | i + 1, k + 1, h => by
    cases lt_succ_cases i k (Nat.le_of_succ_le_succ h) with
    | inl h1 => exact Or.inl (Nat.succ_lt_succ h1)
    | inr h2 => exact Or.inr (congrArg Nat.succ h2)

variable (m : Nat)

theorem zeros_get (f : Zp m → Int) : ∀ k, Zeros ((CMInert.allZ m k).map f) → ∀ i, i < k → f (mk m i) = 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    have h' : Zeros ((CMInert.allZ m k).map f ++ [f (mk m k)]) := by rw [← map_app f (mk m k)]; exact h
    obtain ⟨hz, hx⟩ := zeros_app _ _ h'
    cases lt_succ_cases i k hi with
    | inl h1 => exact zeros_get f k hz i h1
    | inr h2 => rw [h2]; exact hx

theorem onehot_idx (f : Zp m → Int) : ∀ k, OneHot ((CMInert.allZ m k).map f) →
    ∃ j, j < k ∧ (f (mk m j) = 1 ∨ f (mk m j) = -1) ∧ ∀ i, i < k → i ≠ j → f (mk m i) = 0
  | 0, h => (h : False).elim
  | k + 1, h => by
    have h' : OneHot ((CMInert.allZ m k).map f ++ [f (mk m k)]) := by rw [← map_app f (mk m k)]; exact h
    cases onehot_app _ _ h' with
    | inl h1 =>
      obtain ⟨j, hj, hpm, hz⟩ := onehot_idx f k h1.1
      refine ⟨j, Nat.lt_succ_of_lt hj, hpm, fun i hi hij => ?_⟩
      cases lt_succ_cases i k hi with
      | inl h3 => exact hz i h3 hij
      | inr h4 => rw [h4]; exact h1.2
    | inr h2 =>
      refine ⟨k, Nat.lt_succ_self k, h2.2, fun i hi hik => ?_⟩
      cases lt_succ_cases i k hi with
      | inl h3 => exact zeros_get m f k h2.1 i h3
      | inr h4 => exact absurd h4 hik

/-- **one-hot over all of 𝔽_ℓ**: f j = ±1 at one j, f b = 0 for b ≠ j. -/
theorem onehot_L (f : Zp m → Int) (h : OneHot ((L m).map f)) :
    ∃ j : Zp m, (f j = 1 ∨ f j = -1) ∧ ∀ b, b ≠ j → f b = 0 := by
  obtain ⟨j, hj, hpm, hz⟩ := onehot_idx m f (m + 1) h
  refine ⟨mk m j, hpm, fun b hb => ?_⟩
  rw [← mk_val m b]
  exact hz b.val b.property (fun e => hb ((mk_val m b).symm.trans (congrArg (mk m) e)))

end OneHotIdx

#print axioms OneHotIdx.map_app
#print axioms OneHotIdx.map_map
#print axioms OneHotIdx.zeros_app
#print axioms OneHotIdx.onehot_app
#print axioms OneHotIdx.lt_succ_cases
#print axioms OneHotIdx.zeros_get
#print axioms OneHotIdx.onehot_idx
#print axioms OneHotIdx.onehot_L
