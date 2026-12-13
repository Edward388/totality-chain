/-
  T330 piece 1096. found/Pnp1096 -- if NP_RM is inside P_RM, P_RM has no fixed circuit size
  (route (a)-3: the hard language of Pnp1038 is at level 3 of the hierarchy and has no circuits of
  encoding length pe e n; under NP_RM inside P_RM the hierarchy collapses into P_RM (Pnp1093), so
  that language is decided by a register program. Read backwards: if every P_RM language had
  circuits of one fixed polynomial size pe e n, NP_RM would not be inside P_RM).

  p_hard, sep_of_small.
    * p_hard, sep_of_small.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1093

namespace Found.Pnp1096

open Found.Pnp3 (PE)
open Found.Owf4 (InPrm InNPrm)
open Found.Pnp1038 (SmallE)

theorem p_hard (h : forall L, InNPrm L -> InPrm L) (e : PE) :
    Exists fun L => InPrm L /\ (SmallE e L -> False) :=
  match Found.Pnp1038.sig3_hard e with
  | ⟨L, h3, hn⟩ => ⟨L, Found.Pnp1093.ph_collapse h 3 L h3, hn⟩

theorem sep_of_small (e : PE) (hs : forall L, InPrm L -> SmallE e L) :
    (forall L, InNPrm L -> InPrm L) -> False :=
  fun h => match p_hard h e with
    | ⟨L, hp, hn⟩ => hn (hs L hp)

end Found.Pnp1096

#print axioms Found.Pnp1096.p_hard
#print axioms Found.Pnp1096.sep_of_small
