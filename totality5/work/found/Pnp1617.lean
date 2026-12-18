/-
  T330 piece 1617. found/Pnp1617 -- the goal block check followed by the acceptance compare (route
  (a)-2, PNP_MAP note 91 progress 257): a check that either rejects or ends at e with facts A and B that
  do not mention the end state, the window ready state WReady and a further fact C on the end state
  (the shape of c2_runo, Pnp1602, with A its goal block facts and B the entry equations SkEq) is
  followed by the acceptance compare AccAt (Pnp1552) through last_run (Pnp1559): the run either
  rejects or keeps A and B and leaves at the pc compare exit (last_c2). At the accept exit the table
  pc of the goal block passes accPc (last_ok of Pnp1559).

  last_c2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1559

namespace Found.Pnp1617

open Found.Pnp70 (bsel)
open Found.Pnp774 (IIns binV)
open Found.Pnp779 (onesL)
open Found.Pnp799 (IRuns)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1353 (eqB)
open Found.Pnp1432 (WReady)
open Found.Pnp1552 (AccAt)

theorem last_c2 (xs : List (List Bool)) (q : List IIns) (o0 e a k R W s a1 a2 Y Nn : Nat) (ps jv : List Bool)
    (he : AccAt q e a k (R + 24 + 5) (R + 24) (R + 24 + 6) (R + 24 + 13) (R + 24 + 14) (R + 24 + 15)
      (R + 24 + 16) (R + 24 + 17) a1 a2 Y Nn ps)
    (x0 : Nat -> List Bool) (A B : Prop) (C : (Nat -> List Bool) -> Prop)
    (h0 : Exists fun N => Exists fun z =>
      (A /\ IRuns xs q N o0 x0 e z /\ B /\ WReady R W s jv z /\ C z) \/ IRuns xs q N o0 x0 Nn z) :
    Exists fun N => Exists fun y =>
      ((A /\ B) /\ IRuns xs q N o0 x0 (bsel (eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) (onesL a)) Y Nn) y) \/
      IRuns xs q N o0 x0 Nn y := by
  refine Found.Pnp1559.last_run xs q o0 e a k R W s a1 a2 Y Nn ps jv he x0 (A /\ B) ?_
  obtain ⟨N, z, hz⟩ := h0
  cases hz with
  | inl t => exact ⟨N, z, Or.inl ⟨t.2.1, ⟨t.1, t.2.2.1⟩, t.2.2.2.1⟩⟩
  | inr r => exact ⟨N, z, Or.inr r⟩

end Found.Pnp1617

#print axioms Found.Pnp1617.last_c2
