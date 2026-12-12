/-
  T330 piece 809. found/Pnp809 -- the circuit route closed into P != NP for register machines
  (route (a)-3, step (a3-1): the two open cells as the only hypotheses).

  Ok m F k is any admissibility condition on the size parameters (polynomial bounds). EW (the
  easy-witness cell A3-EW): if every NP_RM language is in P/poly, the diagonal language Ld A B has
  circuit witnesses for some admissible m, F, k. SAT (the cell A3-SAT): for every admissible m, F, k
  the described tables have a fast check within time A. Then not every NP_RM language is in P_RM
  (ew_sat_pne): P_RM is inside P/poly (Pnp757.p_rm_ppoly), so NP_RM inside P_RM gives the premise
  of EW, and EW with SAT contradicts the hierarchy (Pnp806.frame_circ). The same with P/poly in
  place of P_RM (ew_sat_ppoly).
    * ew_sat_ppoly, ew_sat_pne.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp806
import found.Pnp757

namespace Found.Pnp809

open Found.Pnp3 (PE)
open Found.Pnp679 (InPpoly)
open Found.Owf4 (InNPrm InPrm)
open Found.Pnp667 (FastCheck)
open Found.Pnp806 (ExT EasyCirc frame_circ)

theorem ew_sat_ppoly (A B : PE) (Ok : (Nat -> Nat) -> (Nat -> Nat) -> (Nat -> Nat) -> Prop)
    (EW : (forall L, InNPrm L -> InPpoly L) -> Exists fun m => Exists fun F => Exists fun k =>
      Ok m F k /\ EasyCirc A B m F k)
    (SAT : forall m F k, Ok m F k -> FastCheck A B (ExT m F k)) :
    Not (forall L, InNPrm L -> InPpoly L) :=
  fun hall => match EW hall with
    | ⟨m, F, k, hok, he⟩ => frame_circ A B m F k he (SAT m F k hok)

theorem ew_sat_pne (A B : PE) (Ok : (Nat -> Nat) -> (Nat -> Nat) -> (Nat -> Nat) -> Prop)
    (EW : (forall L, InNPrm L -> InPpoly L) -> Exists fun m => Exists fun F => Exists fun k =>
      Ok m F k /\ EasyCirc A B m F k)
    (SAT : forall m F k, Ok m F k -> FastCheck A B (ExT m F k)) :
    Not (forall L, InNPrm L -> InPrm L) :=
  fun hall => ew_sat_ppoly A B Ok EW SAT (fun L hL => Found.Pnp757.p_rm_ppoly L (hall L hL))

end Found.Pnp809

#print axioms Found.Pnp809.ew_sat_ppoly
#print axioms Found.Pnp809.ew_sat_pne
