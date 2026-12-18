/-
  hodge/FinN.lean — HODGE goal HC-T3c-2 (one index for finitely many limits): if for every x of a finite list l a
  property P x n holds for all n from some N_x on, then one N works for all x of l at once (N = the sum of the N_x).
  Used to turn the pointwise statements DistC (each with its own N) at the finitely many corners of one grid into a
  statement at one approximation index.
    fin_N        the statement
    fin_N2       the same for two families on the same list
  Lean 4 core. Proofs by hand.
-/

namespace FinN

/-- **One index for finitely many eventual statements.** -/
theorem fin_N {α : Type} (P : α → Nat → Prop) :
    ∀ l : List α, (∀ x, x ∈ l → ∃ N, ∀ n, N ≤ n → P x n) → ∃ N, ∀ x, x ∈ l → ∀ n, N ≤ n → P x n
  | [], _ => ⟨0, fun _ hx => nomatch hx⟩
  | a :: l, h => by
    obtain ⟨Na, ha⟩ := h a (List.Mem.head _)
    obtain ⟨Nl, hl⟩ := fin_N P l (fun x hx => h x (List.Mem.tail _ hx))
    refine ⟨Na + Nl, fun x hx n hn => ?_⟩
    cases hx with
    | head => exact ha n (Nat.le_trans (Nat.le_add_right Na Nl) hn)
    | tail _ hx' => exact hl x hx' n (Nat.le_trans (Nat.le_add_left Nl Na) hn)

/-- **Two families at once.** -/
theorem fin_N2 {α : Type} (P Q : α → Nat → Prop) (l : List α)
    (hP : ∀ x, x ∈ l → ∃ N, ∀ n, N ≤ n → P x n) (hQ : ∀ x, x ∈ l → ∃ N, ∀ n, N ≤ n → Q x n) :
    ∃ N, ∀ x, x ∈ l → ∀ n, N ≤ n → P x n ∧ Q x n := by
  obtain ⟨N1, h1⟩ := fin_N P l hP
  obtain ⟨N2, h2⟩ := fin_N Q l hQ
  exact ⟨N1 + N2, fun x hx n hn =>
    ⟨h1 x hx n (Nat.le_trans (Nat.le_add_right N1 N2) hn), h2 x hx n (Nat.le_trans (Nat.le_add_left N2 N1) hn)⟩⟩

end FinN

#print axioms FinN.fin_N
#print axioms FinN.fin_N2
