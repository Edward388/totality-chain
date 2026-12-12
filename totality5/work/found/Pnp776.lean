/-
  T330 piece 776. found/Pnp776 -- the PPST argument assembled from its three parts (route (a)-2,
  step (ix): Santhanam, Theorem 2.5, at t = n on the register machine).

  S stands for the guess-bounded class of Santhanam (Sigma_2 machines with time o(n) and o(n)
  guesses before the last phase, on the indexed model of Pnp774). The two remaining parts are
  stated as hypotheses: sim (Proposition 2.4, which needs the segregator step (vii)): every
  DLIN_RM language is in S; hier (Lemma 2.2, a diagonalization): some linear Pi_2 language is not
  in S. With Pnp768.pi2_collapse (Lemma 2.3) they give that NLIN_RM is not inside DLIN_RM
  (ppst_sep). The proof shows that the conclusion needs only these two parts.
    * ppst_sep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp768

namespace Found.Pnp776

open Found.Pnp767 (InDLIN InNLIN)
open Found.Pnp768 (InPi2LIN pi2_collapse)

/-- The three parts give the separation. -/
theorem ppst_sep (S : (List Bool -> Bool) -> Prop) (sim : forall L, InDLIN L -> S L)
    (hier : Exists fun L => InPi2LIN L /\ Not (S L)) : Not (forall L, InNLIN L -> InDLIN L) :=
  fun h => match hier with
    | ⟨L, hL, hS⟩ => hS (sim L (pi2_collapse h L hL))

end Found.Pnp776

#print axioms Found.Pnp776.ppst_sep
