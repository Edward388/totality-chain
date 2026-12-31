/-
  lib/ChoicesList.lean — T46 shared library, cycle 331 (G10-5a): the full list of choices.

    snoc_decomp      l ≠ [] ⇒ ∃ l₀ k, l = l₀ ++ [k]
    snoc_inj         |l| = |l'|, l ++ [k] = l' ++ [k'] ⇒ l = l' ∧ k = k'
    mem_choices      |l| = r, values < n ⇒ l ∈ choices n r
    dist_choices     choices n r is duplicate-free (equality of List Nat)
  Lean 4 core only, no axioms.
-/
import lib.PermProd

namespace LibChoices
open LibDetExpand LibPoly LibSum

theorem snoc_decomp : ∀ (l : List Nat), l ≠ [] → ∃ l₀ k, l = l₀ ++ [k]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: l, _ => by
    obtain ⟨l₀, k, e⟩ := snoc_decomp (b :: l) (fun h => nomatch h)
    exact ⟨a :: l₀, k, by rw [e]; rfl⟩

theorem snoc_inj : ∀ (l l' : List Nat) (k k' : Nat), l.length = l'.length → l ++ [k] = l' ++ [k'] → l = l' ∧ k = k'
  | [], [], k, k', _, e => ⟨rfl, List.head_eq_of_cons_eq e⟩
  | [], _ :: _, _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, _, h, _ => Nat.noConfusion h
  | a :: l, b :: l', k, k', h, e => by
    have e1 : a = b := List.head_eq_of_cons_eq e
    have e2 : l ++ [k] = l' ++ [k'] := List.tail_eq_of_cons_eq e
    obtain ⟨e3, e4⟩ := snoc_inj l l' k k' (Nat.succ.inj h) e2
    exact ⟨by rw [e1, e3], e4⟩

theorem bindL_mem {f : List Nat → List (List Nat)} {x a : List Nat} : ∀ {ls : List (List Nat)}, a ∈ ls → x ∈ f a → x ∈ bindL f ls
  | [], h, _ => nomatch h
  | b :: ls, h, hx => by
    cases h with
    | head => exact LibEulerFF.mem_app_l _ hx
    | tail _ h' => exact LibEulerFF.mem_app_r _ (bindL_mem h' hx)

theorem mem_choices (n : Nat) : ∀ (r : Nat) (l : List Nat), l.length = r → (∀ x, x ∈ l → x < n) → l ∈ choices n r
  | 0, l, h, _ => by
    cases l with
    | nil => exact .head _
    | cons _ _ => exact Nat.noConfusion h
  | r + 1, l, h, hv => by
    obtain ⟨l₀, k, e⟩ := snoc_decomp l (fun e => by rw [e] at h; exact Nat.noConfusion h)
    rw [e] at h hv ⊢
    have hl0 : l₀.length = r := by rw [LibEulerFF.len_app] at h; exact Nat.succ.inj h
    have hk : k < n := hv k (LibEulerFF.mem_app_r _ (.head _))
    exact bindL_mem (mem_choices n r l₀ hl0 (fun x hx => hv x (LibEulerFF.mem_app_l _ hx)))
      (LibFFInst.mem_map_of (fun k => l₀ ++ [k]) (LibFFInst.mem_rng_of n k hk))

theorem mem_app_or {A : Type} {x : A} : ∀ {l m : List A}, x ∈ l ++ m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ h' =>
      cases mem_app_or h' with
      | inl h1 => exact Or.inl (.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem dist_append' {A : Type} : ∀ (l m : List A), Dist l → Dist m → (∀ x, x ∈ l → x ∈ m → False) → Dist (l ++ m)
  | [], _, _, hm, _ => hm
  | a :: l, m, ⟨h1, h2⟩, hm, hdis => by
    refine ⟨fun b hb e => ?_, dist_append' l m h2 hm (fun x hx hxm => hdis x (.tail _ hx) hxm)⟩
    cases mem_app_or hb with
    | inl h => exact h1 b h e
    | inr h => rw [e] at h; exact hdis a (.head _) h

theorem dist_map' {A B : Type} (f : A → B) : ∀ (l : List A), Dist l → (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) → Dist (l.map f)
  | [], _, _ => trivial
  | a :: l, ⟨h1, h2⟩, hinj => by
    refine ⟨fun b hb e => ?_, dist_map' f l h2 (fun x y hx hy e => hinj x y (.tail _ hx) (.tail _ hy) e)⟩
    obtain ⟨c, hc, ec⟩ := LibEulerFF.mem_map_inv f hb
    exact h1 c hc (hinj c a (.tail _ hc) (.head _) (ec.trans e))

theorem dist_choices (n : Nat) : ∀ r, Dist (choices n r)
  | 0 => ⟨(fun _ h => nomatch h), trivial⟩
  | r + 1 => by
    show Dist (bindL (fun l => (rng n).map (fun k => l ++ [k])) (choices n r))
    have key : ∀ (ls : List (List Nat)), Dist ls → (∀ l, l ∈ ls → l.length = r) →
        Dist (bindL (fun l => (rng n).map (fun k => l ++ [k])) ls) := by
      intro ls
      induction ls with
      | nil => intro _ _; trivial
      | cons l ls ih =>
        intro ⟨h1, h2⟩ hlen
        apply dist_append'
        · exact dist_map' _ (rng n) (LibGaussTwo.dist_rng n) (fun x y _ _ e => (snoc_inj l l x y rfl e).2)
        · exact ih h2 (fun l' h => hlen l' (.tail _ h))
        · intro x hx hx2
          obtain ⟨k, _, e1⟩ := LibEulerFF.mem_map_inv (fun k => l ++ [k]) hx
          obtain ⟨l', hl', hx'⟩ := mem_bindL hx2
          obtain ⟨k', _, e2⟩ := LibEulerFF.mem_map_inv (fun k => l' ++ [k]) hx'
          have := snoc_inj l l' k k' (by rw [hlen l (.head _), hlen l' (.tail _ hl')]) (e1.trans e2.symm)
          exact h1 l' hl' this.1.symm
    exact key (choices n r) (dist_choices n r) (len_choices n r)

end LibChoices
#print axioms LibChoices.mem_choices
#print axioms LibChoices.dist_choices

#print axioms LibChoices.snoc_decomp
#print axioms LibChoices.snoc_inj
#print axioms LibChoices.bindL_mem
#print axioms LibChoices.mem_app_or
#print axioms LibChoices.dist_append'
#print axioms LibChoices.dist_map'
