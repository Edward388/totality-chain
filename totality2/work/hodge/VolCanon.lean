/-
  hodge/VolCanon.lean — HODGE goal HC-R2a (the Fubini–Study form is canonical): the form volForm N m of
  stmt/hodgef/Alg is Canonical N (stmt/hodgef/Basic): its index lists are increasing and at most N
  (hodge/SubsetsIncr), and no pair (I, J) appears twice (hodge/SubsetsNodup).
    pw_map_rel   Pairwise R of a map, from distinct inputs
    fold_mem     a term of the fold comes from one of the blocks
    fold_pw      the fold is pairwise R
    vol_canon    the statement
  Lean 4 core plus hodge/SubsetsNodup. Proofs by hand.
-/
import hodge.SubsetsNodup

namespace VolCanon
open Open.HodgeF SubsetsIncr SubsetsNodup

/-- Two terms with different index pairs. -/
def DiffIJ (a b : FTerm) : Prop := ¬ (a.I = b.I ∧ a.J = b.J)

theorem pw_map_rel {α β : Type} (R : β → β → Prop) (f : α → β) (hf : ∀ x y, x ≠ y → R (f x) (f y)) :
    ∀ l : List α, l.Pairwise (fun a b => a ≠ b) → (l.map f).Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    cases h with
    | cons ha hl =>
      refine List.Pairwise.cons (fun y hy => ?_) (pw_map_rel R f hf l hl)
      obtain ⟨x, hx, e⟩ := mem_map_ex f l hy
      rw [e]
      exact hf a x (ha x hx)

theorem fold_mem (G : List Nat → Form) : ∀ (l : List (List Nat)) (acc : Form) (τ : FTerm),
    τ ∈ l.foldl (fun acc I => acc ++ G I) acc → τ ∈ acc ∨ ∃ I, I ∈ l ∧ τ ∈ G I
  | [], _, _, h => Or.inl h
  | I :: l, acc, τ, h => by
    cases fold_mem G l (acc ++ G I) τ h with
    | inl h1 =>
      cases mem_app_or acc (G I) h1 with
      | inl h2 => exact Or.inl h2
      | inr h2 => exact Or.inr ⟨I, List.Mem.head _, h2⟩
    | inr h1 =>
      obtain ⟨I', hI', hτ⟩ := h1
      exact Or.inr ⟨I', List.Mem.tail _ hI', hτ⟩

theorem fold_pw (G : List Nat → Form) (hG : ∀ I, (G I).Pairwise DiffIJ) (hGI : ∀ I τ, τ ∈ G I → τ.I = I) :
    ∀ (l : List (List Nat)) (acc : Form), acc.Pairwise DiffIJ → (∀ τ, τ ∈ acc → ¬ τ.I ∈ l) →
      l.Pairwise (fun a b => a ≠ b) → (l.foldl (fun acc I => acc ++ G I) acc).Pairwise DiffIJ
  | [], _, h, _, _ => h
  | I :: l, acc, h, hacc, hl => by
    cases hl with
    | cons hI hl' =>
      refine fold_pw G hG hGI l (acc ++ G I) ?_ ?_ hl'
      · refine pw_app _ acc (G I) h (hG I) (fun a ha b hb e => ?_)
        have e1 : a.I = I := e.1.trans (hGI I b hb)
        exact hacc a ha (by rw [e1]; exact List.Mem.head _)
      · intro τ hτ hm
        cases mem_app_or acc (G I) hτ with
        | inl h1 => exact hacc τ h1 (List.Mem.tail _ hm)
        | inr h1 =>
          rw [hGI I τ h1] at hm
          exact hI I hm rfl

/-- **The Fubini–Study form is canonical.** -/
theorem vol_canon (N m : Nat) : Canonical N (volForm N m) := by
  let G : List Nat → Form := fun I => (subsets m (N + 1)).map (fun J =>
    ({ coef := fun z => gdet m (I.map (fun j => J.map (fun k => hFS z j k))), I := I, J := J } : FTerm))
  have hGI : ∀ I τ, τ ∈ G I → τ.I = I := fun I τ h => by
    obtain ⟨J, _, e⟩ := mem_map_ex _ _ h
    rw [e]
  have hGJ : ∀ I τ, τ ∈ G I → τ.J ∈ subsets m (N + 1) := fun I τ h => by
    obtain ⟨J, hJ, e⟩ := mem_map_ex _ _ h
    rw [e]
    exact hJ
  have hG : ∀ I, (G I).Pairwise DiffIJ := fun I =>
    pw_map_rel DiffIJ _ (fun x y hxy e => hxy e.2) _ (subsets_nodup m (N + 1))
  constructor
  · intro τ hτ
    cases fold_mem G (subsets m (N + 1)) [] τ hτ with
    | inl h => exact nomatch h
    | inr h =>
      obtain ⟨I, hI, hτI⟩ := h
      have e := hGI I τ hτI
      have hi := subsets_incr m (N + 1) I hI
      have hj := subsets_incr m (N + 1) τ.J (hGJ I τ hτI)
      rw [e]
      exact ⟨hi.1, hj.1, fun i h => Nat.le_of_lt_succ (hi.2 i h), fun j h => Nat.le_of_lt_succ (hj.2 j h)⟩
  · exact fold_pw G hG hGI (subsets m (N + 1)) [] List.Pairwise.nil (fun _ h => nomatch h) (subsets_nodup m (N + 1))

end VolCanon

#print axioms VolCanon.DiffIJ
#print axioms VolCanon.pw_map_rel
#print axioms VolCanon.fold_mem
#print axioms VolCanon.fold_pw
#print axioms VolCanon.vol_canon
