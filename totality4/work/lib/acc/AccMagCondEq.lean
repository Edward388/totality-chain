/-
  lib/acc/AccMagCondEq.lean — T46 shared library, P vs NP cell 5' (S5, GoodW, items (l), (m) of work/PNP_MAG.md):
  the conditional and per-exponent forms of GoodW carry no information beyond the goal itself.
  A k: the size assumption on Σ3SAT at exponent k; G k: GoodWD at c = cK k; bridge: A k → ¬ G k (MMW, window 5).
    cond_goodw_iff_l, cond_goodw_iff_r   (A k → G k) holds exactly when ¬ A k (two directions, no propext)
    goal_of_cond                       ∀ k, (A k → G k) gives ∀ k, ¬ A k (the S5 conclusion)
    unif_of_each                       a family of per-k proofs is already the uniform ∀ k statement
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagKhrMod

namespace LibAccMagCondEq

theorem cond_goodw_iff_l {A G : Prop} (bridge : A → ¬ G) (h : A → G) : ¬ A := fun a => bridge a (h a)

theorem cond_goodw_iff_r {A G : Prop} (h : ¬ A) : A → G := fun a => absurd a h

theorem goal_of_cond (A G : Nat → Prop) (bridge : ∀ k, A k → ¬ G k) (h : ∀ k, A k → G k) : ∀ k, ¬ A k :=
  fun k => cond_goodw_iff_l (bridge k) (h k)

theorem cond_of_goal (A G : Nat → Prop) (h : ∀ k, ¬ A k) : ∀ k, A k → G k :=
  fun k => cond_goodw_iff_r (h k)

theorem unif_of_each (G : Nat → Prop) (h : ∀ k, G k) (k : Nat) : G k := h k

end LibAccMagCondEq

#print axioms LibAccMagCondEq.cond_goodw_iff_l
#print axioms LibAccMagCondEq.cond_goodw_iff_r
#print axioms LibAccMagCondEq.goal_of_cond
#print axioms LibAccMagCondEq.cond_of_goal
#print axioms LibAccMagCondEq.unif_of_each
