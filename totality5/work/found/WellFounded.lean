/-
  T125. found/WellFounded — foundation versus anti-foundation as a
  condition on the same graph coordinate (T105, T109 reused).
  * Condition WF + extensional on a graph: no decoration is a member of
    itself (foundation holds on the decorated part).
  * Condition "has a loop": the decoration of the looping node is a member
    of itself (an Ω).
  So the initial-algebra point (V, T109) and the final-coalgebra point
  (AFA, T105) are the two values of one condition on (N, E).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Mostowski

namespace Found

namespace WFvsAFA

open AFA

variable {N : Type} (E : N → N → Prop)

theorem wf_no_self_member (hW : WF.WellFounded' E) (hX : WF.Extensional E) (n : N) :
    ¬ Mem (dec ⟨N, E⟩ n) (dec ⟨N, E⟩ n) :=
  fun ⟨c, e, h⟩ => match h with
  | ⟨S, hS, s⟩ =>
    have eq : n = c := WF.bisim_eq E hW hX (S := S) hS n c s
    WF.no_loop E hW n (eq ▸ e)

theorem loop_self_member (n : N) (h : E n n) : Mem (dec ⟨N, E⟩ n) (dec ⟨N, E⟩ n) :=
  ⟨n, h, eqv_refl _⟩

end WFvsAFA

end Found

#print axioms Found.WFvsAFA.wf_no_self_member
#print axioms Found.WFvsAFA.loop_self_member
