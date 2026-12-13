/-
  T330 piece 1102. found/Pnp1102 -- a level closed under complement absorbs the levels above it
  (route (a)-3: if every complement of a SigK (j + 1) language is again at level j + 1, then a
  language at level j + 2 -- a bounded existential quantifier over the complement of a level j + 1
  language -- is a bounded existential quantifier over a level j + 1 language, which merges into
  level j + 1 by Pnp1099; induction on the height. With j = 1: Sigma_2 = Pi_2 puts the whole
  hierarchy into Sigma_2; with j = 0 this is Pnp1093 again).

  collapse_up.
    * collapse_up.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1099

namespace Found.Pnp1102

open Found.Pnp914 (SigK)

/-- If level j + 1 is closed under complement, every level above it collapses to it. -/
theorem collapse_up (j : Nat) (hc : forall L, SigK (j + 1) L -> SigK (j + 1) (fun x => !(L x))) :
    forall (k : Nat) (L : List Bool -> Bool), SigK (j + 1 + k) L -> SigK (j + 1) L
  | 0, _, h => h
  | k + 1, L, ⟨V, b, hv, hL⟩ =>
    Found.Pnp1099.sig_proj j (fun w => !(V w)) (hc V (collapse_up j hc k V hv)) b L hL

end Found.Pnp1102

#print axioms Found.Pnp1102.collapse_up
