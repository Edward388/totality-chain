/-
  T330 piece 1209. found/Pnp1209 -- the diagonal step on string lists (route (a)-2, PNP_MAP note 91
  progress 17, step (v), the list form of Pnp781: if a language Sim meets every language of a class S
  somewhere (for each L in S some input where Sim and L agree), then the flipped language !Sim is not
  in S; if moreover !Sim is a linear Pi_2 language over DLINL and DLINL is inside S, the PPST argument
  of Pnp1110 gives that NL DLINL is not inside DLINL).

  not_self, diag_outL, ppst_sep2L.
    * diag_outL, ppst_sep2L.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1110

namespace Found.Pnp1209

open Found.Pnp1109 (NL Pi2L)
open Found.Pnp1110 (DLINL ppst_sepL)

theorem not_self (b : Bool) (h : b = !b) : False := by
  cases b with
  | false => exact Bool.noConfusion h
  | true => exact Bool.noConfusion h

/-- A language that meets every language of S is, flipped, outside S. -/
theorem diag_outL (S : (List (List Bool) -> Bool) -> Prop) (Sim : List (List Bool) -> Bool)
    (meet : forall L, S L -> Exists fun xs => Sim xs = L xs) : Not (S (fun xs => !(Sim xs))) :=
  fun h => match meet _ h with
    | ⟨xs, e⟩ => not_self (Sim xs) e

/-- The separation from a simulation into S and a meeting language whose flip is linear Pi_2. -/
theorem ppst_sep2L (S : (List (List Bool) -> Bool) -> Prop) (sim : forall L, DLINL L -> S L)
    (Sim : List (List Bool) -> Bool) (meet : forall L, S L -> Exists fun xs => Sim xs = L xs)
    (hpi : Pi2L DLINL (fun xs => !(Sim xs))) : Not (forall L, NL DLINL L -> DLINL L) :=
  ppst_sepL S sim ⟨_, hpi, diag_outL S Sim meet⟩

end Found.Pnp1209

#print axioms Found.Pnp1209.not_self
#print axioms Found.Pnp1209.diag_outL
#print axioms Found.Pnp1209.ppst_sep2L
