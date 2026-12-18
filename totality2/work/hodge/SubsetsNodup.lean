/-
  hodge/SubsetsNodup.lean — HODGE goal HC-R2a (the Fubini–Study form is canonical, second part): the index lists of
  stmt/hodgef/Alg.subsets m b are pairwise distinct. The lists of the first part have entries below b
  (hodge/SubsetsIncr), those of the second part end in b.
    pw_app         Pairwise of an append
    pw_map         Pairwise distinct is kept by an injective map
    snoc_inj       l ++ [b] = l' ++ [b] gives l = l'
    snoc_mem       b is in l ++ [b]
    subsets_nodup  the statement
  Lean 4 core plus hodge/SubsetsIncr. Proofs by hand.
-/
import hodge.SubsetsIncr

namespace SubsetsNodup
open Open.HodgeF SubsetsIncr

theorem pw_app {α : Type} (R : α → α → Prop) : ∀ (l1 l2 : List α), l1.Pairwise R → l2.Pairwise R →
    (∀ a, a ∈ l1 → ∀ b, b ∈ l2 → R a b) → (l1 ++ l2).Pairwise R
  | [], _, _, h2, _ => h2
  | a :: l1, l2, h1, h2, h => by
    cases h1 with
    | cons ha hl1 =>
      refine List.Pairwise.cons (fun b hb => ?_) (pw_app R l1 l2 hl1 h2 (fun x hx y hy => h x (List.Mem.tail _ hx) y hy))
      cases mem_app_or l1 l2 hb with
      | inl hb1 => exact ha b hb1
      | inr hb2 => exact h a (List.Mem.head _) b hb2

theorem pw_map {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Pairwise (fun a b => a ≠ b) → (l.map f).Pairwise (fun a b => a ≠ b)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    cases h with
    | cons ha hl =>
      refine List.Pairwise.cons (fun y hy => ?_) (pw_map f hf l hl)
      obtain ⟨x, hx, e⟩ := mem_map_ex f l hy
      rw [e]
      exact fun e2 => ha x hx (hf a x e2)

theorem snoc_inj (b : Nat) : ∀ l l' : List Nat, l ++ [b] = l' ++ [b] → l = l'
  | [], [], _ => rfl
  | [], _ :: l', e => by
    have e2 : [] = l' ++ [b] := List.cons.inj e |>.2
    cases l' with
    | nil => nomatch e2
    | cons _ _ => nomatch e2
  | _ :: l, [], e => by
    have e2 : l ++ [b] = [] := List.cons.inj e |>.2
    cases l with
    | nil => nomatch e2
    | cons _ _ => nomatch e2
  | a :: l, a' :: l', e => by
    have h := List.cons.inj e
    rw [h.1, snoc_inj b l l' h.2]

theorem snoc_mem (b : Nat) : ∀ l : List Nat, b ∈ l ++ [b]
  | [] => List.Mem.head _
  | _ :: l => List.Mem.tail _ (snoc_mem b l)

/-- **The index lists of subsets m b are pairwise distinct.** -/
theorem subsets_nodup : ∀ m b : Nat, (subsets m b).Pairwise (fun a b => a ≠ b)
  | 0, 0 => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | 0, _ + 1 => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | _ + 1, 0 => List.Pairwise.nil
  | m + 1, b + 1 => by
    refine pw_app _ _ _ (subsets_nodup (m + 1) b)
      (pw_map (fun l => l ++ [b]) (fun x y e => snoc_inj b x y e) _ (subsets_nodup m b)) ?_
    intro x hx y hy e
    obtain ⟨l0, _, ey⟩ := mem_map_ex _ _ hy
    have hb : b ∈ x := by
      rw [e, ey]
      exact snoc_mem b l0
    exact Nat.lt_irrefl b ((subsets_incr (m + 1) b x hx).2 b hb)

end SubsetsNodup

#print axioms SubsetsNodup.pw_app
#print axioms SubsetsNodup.pw_map
#print axioms SubsetsNodup.snoc_inj
#print axioms SubsetsNodup.snoc_mem
#print axioms SubsetsNodup.subsets_nodup
