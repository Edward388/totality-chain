/-
  T330 piece 1559. found/Pnp1559 -- the last node check (route (a)-2, PNP_MAP note 91 progress 192,
  check (C2) at the last node): a check that either rejects or ends at e with facts E and the window
  block WReady R W s jv (as c2_run, Pnp1557, does), followed by the acceptance check AccAt (Pnp1552)
  at e placed on the window block (acc_win, Pnp1558), is one run that either rejects or ends at the
  exit chosen by the pc compare, with E kept. When that exit is the accept exit Y (distinct from the
  reject exit Nn), the acceptance test accPc a holds on the table value of the node j + 1 whose node
  bits are jv (last_ok, with acc_ok).

  last_run, last_ok.
    * last_run, last_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1558

namespace Found.Pnp1559

open Found.Pnp70 (bsel)
open Found.Pnp774 (IIns binV)
open Found.Pnp779 (onesL)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1353 (eqB)
open Found.Pnp1432 (WReady)
open Found.Pnp1479 (tv)
open Found.Pnp1502 (pcTab)
open Found.Pnp1549 (accPc)
open Found.Pnp1552 (AccAt)

/-- A check ending with the window block, then the acceptance check. -/
theorem last_run (xs : List (List Bool)) (q : List IIns) (o0 e a k R W s a1 a2 Y Nn : Nat) (ps jv : List Bool)
    (he : AccAt q e a k (R + 24 + 5) (R + 24) (R + 24 + 6) (R + 24 + 13) (R + 24 + 14) (R + 24 + 15)
      (R + 24 + 16) (R + 24 + 17) a1 a2 Y Nn ps)
    (x0 : Nat -> List Bool) (E : Prop)
    (h0 : Exists fun N => Exists fun z => (IRuns xs q N o0 x0 e z /\ E /\ WReady R W s jv z) \/ IRuns xs q N o0 x0 Nn z) :
    Exists fun N => Exists fun y =>
      (E /\ IRuns xs q N o0 x0 (bsel (eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) (onesL a)) Y Nn) y) \/
      IRuns xs q N o0 x0 Nn y := by
  obtain ⟨N0, z, h⟩ := h0
  cases h with
  | inr r => exact ⟨N0, z, Or.inr r⟩
  | inl b =>
    obtain ⟨N1, y, R1⟩ := Found.Pnp1558.acc_win xs q e a k R W s a1 a2 Y Nn ps jv he z b.2.2
    exact ⟨N0 + N1, y, Or.inl ⟨b.2.1, iruns_seq xs q N0 N1 o0 e _ x0 z y b.1 R1⟩⟩

/-- Ending at the accept exit gives the acceptance test. -/
theorem last_ok (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (ps jv : List Bool)
    (skT : Nat -> List (Prod Nat Nat)) (a j : Nat) (hl : jv.length = W) (hj : binV jv = j + 1)
    (Y Nn : Nat) (hYN : Nat.beq Y Nn = false)
    (h : bsel (eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) (onesL a)) Y Nn = Y) :
    accPc a (tv xs k W nk Ps (pcTab xs k W ps) skT (j + 1)) = true :=
  Found.Pnp1552.acc_ok xs k W nk Ps ps jv skT a j hl hj Y Nn hYN h

end Found.Pnp1559

#print axioms Found.Pnp1559.last_run
#print axioms Found.Pnp1559.last_ok
