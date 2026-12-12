/-
  T330 piece 737. found/Pnp737 -- soundness of a guessed skeleton (route (a)-2, step (v'): in the
  block graph the predecessors depend on the stack heights, so the alternating check guesses the
  heights first).

  The predecessors pr H j and the rule F H j of node j may depend on a skeleton H (the heights at
  the start of each block), but only on H at nodes at most j (locality). The true run v has the
  skeleton Ht with Ht 0 = s0 and Ht (j + 1) = sk (v j). If a guessed skeleton H and values u satisfy
  every local rule under H, H 0 = s0 and H (j + 1) = sk (u j), then H = Ht and u = v everywhere
  (skel_sound). The values computed by comp along the diagonal satisfy every rule (comp_diag), so
  with Pnp716 the check needs only the skeleton and the values on the segregator.
    * diag; le_succ_cases, lt_succ_cases', skel_sound, comp_diag.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp690

namespace Found.Pnp737

open Found.Pnp690 (look comp look_congr comp_eq)

theorem le_succ_cases (j n : Nat) (h : j <= n + 1) : j <= n \/ j = n + 1 := by
  cases Nat.lt_or_ge j (n + 1) with
  | inl hl => exact Or.inl (Nat.le_of_lt_succ hl)
  | inr hg => exact Or.inr (Nat.le_antisymm h hg)

theorem lt_succ_cases' (j n : Nat) (h : j < n + 1) : j < n \/ j = n := by
  cases Nat.lt_or_ge j n with
  | inl hl => exact Or.inl hl
  | inr hg => exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) hg)

/-- A guessed skeleton and values that pass every local check are the true ones. -/
theorem skel_sound {α σ : Type} (pr : (Nat -> σ) -> Nat -> List Nat) (F : (Nat -> σ) -> Nat -> List α -> α)
    (sk : α -> σ) (s0 : σ)
    (hpr : forall H j i, i ∈ pr H j -> i < j)
    (lpr : forall H H' j, (forall m, m <= j -> H m = H' m) -> pr H j = pr H' j)
    (lF : forall H H' j, (forall m, m <= j -> H m = H' m) -> F H j = F H' j)
    (v : Nat -> α) (Ht : Nat -> σ) (hv : forall j, v j = F Ht j (look v (pr Ht j)))
    (ht0 : Ht 0 = s0) (hts : forall j, Ht (j + 1) = sk (v j))
    (u : Nat -> α) (H : Nat -> σ) (hu : forall j, u j = F H j (look u (pr H j)))
    (h0 : H 0 = s0) (hs : forall j, H (j + 1) = sk (u j)) :
    forall n, (forall j, j <= n -> H j = Ht j) /\ (forall j, j < n -> u j = v j)
  | 0 => by
    refine And.intro (fun j hj => ?_) (fun j hj => absurd hj (Nat.not_lt_zero j))
    cases j with
    | zero => rw [h0, ht0]
    | succ j => exact absurd hj (Nat.not_succ_le_zero j)
  | n + 1 => by
    have ih := skel_sound pr F sk s0 hpr lpr lF v Ht hv ht0 hts u H hu h0 hs n
    have un : u n = v n := by
      rw [hu n, hv n, lpr H Ht n ih.1, lF H Ht n ih.1]
      exact congrArg (F Ht n) (look_congr u v (pr Ht n) (fun i hi => ih.2 i (hpr Ht n i hi)))
    refine And.intro (fun j hj => ?_) (fun j hj => ?_)
    · cases le_succ_cases j n hj with
      | inl hl => exact ih.1 j hl
      | inr he => rw [he, hs n, hts n, un]
    · cases lt_succ_cases' j n hj with
      | inl hl => exact ih.2 j hl
      | inr he => rw [he]; exact un

/-- Values computed along the diagonal. -/
def diag {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (j : Nat) : α := comp d pr F (j + 1) j

/-- The diagonal values satisfy every local rule. -/
theorem comp_diag {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (j : Nat) :
    diag d pr F j = F j (look (diag d pr F) (pr j)) := by
  show F j (look (comp d pr F j) (pr j)) = F j (look (diag d pr F) (pr j))
  exact congrArg (F j) (look_congr _ _ (pr j) (fun i hi =>
    comp_eq d pr F hpr j (i + 1) i (hpr j i hi) (Nat.lt_succ_self i)))

end Found.Pnp737

#print axioms Found.Pnp737.le_succ_cases
#print axioms Found.Pnp737.lt_succ_cases'
#print axioms Found.Pnp737.skel_sound
#print axioms Found.Pnp737.comp_diag
