/-
  T330 piece 1628. found/Pnp1628 -- the joined checks followed by the acceptance compare (route (a)-2,
  PNP_MAP note 91 progress 269): a run in the shape of the conclusion of c12_run (Pnp1627) -- either the
  reject exit Nn of check (C2), or any other end O (the failure exits of check (C1)), or the end e of
  check (C2) with facts A and a fact D on some middle state and the end state, where D gives the entry equations Bp and the window ready state at e -- is followed by the
  acceptance compare AccAt through last_c2 (Pnp1617): the run either leaves to Nn, or ends in O, or keeps
  all the facts and leaves at the pc compare exit (c12_acc).

  c12_acc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1617

namespace Found.Pnp1628

open Found.Pnp70 (bsel)
open Found.Pnp774 (IIns binV)
open Found.Pnp779 (onesL)
open Found.Pnp799 (IRuns)
open Found.Pnp1432 (WReady)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)

theorem c12_acc (xs : List (List Bool)) (q : List IIns) (o0 e a k R W s a1 a2 Y Nn : Nat) (ps jv : List Bool)
    (he : Found.Pnp1552.AccAt q e a k (R + 24 + 5) (R + 24) (R + 24 + 6) (R + 24 + 13) (R + 24 + 14) (R + 24 + 15)
      (R + 24 + 16) (R + 24 + 17) a1 a2 Y Nn ps)
    (x : Nat -> List Bool) (O : Nat -> (Nat -> List Bool) -> Prop) (A Bp : Prop) (D : (Nat -> List Bool) -> (Nat -> List Bool) -> Prop)
    (hd : forall y z, D y z -> Bp /\ WReady R W s jv z)
    (h : Exists fun N => Exists fun z =>
      (A /\ (Exists fun y => D y z) /\ IRuns xs q N o0 x e z) \/ IRuns xs q N o0 x Nn z \/ O N z) :
    Exists fun N => Exists fun y =>
      (((A /\ Exists fun y => Exists fun z => D y z) /\ Bp) /\
        IRuns xs q N o0 x (bsel (Found.Pnp1353.eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) (onesL a)) Y Nn) y) \/
      IRuns xs q N o0 x Nn y \/ O N y := by
  obtain ⟨N0, z0, r0⟩ := h
  cases r0 with
  | inr F =>
    cases F with
    | inl F1 => exact ⟨N0, z0, Or.inr (Or.inl F1)⟩
    | inr F2 => exact ⟨N0, z0, Or.inr (Or.inr F2)⟩
  | inl P =>
    obtain ⟨a0, ⟨y0, dy⟩, R0⟩ := P
    have L := Found.Pnp1617.last_c2 xs q o0 e a k R W s a1 a2 Y Nn ps jv he x
      (A /\ Exists fun y => Exists fun z => D y z) Bp (fun _ => True)
      ⟨N0, z0, Or.inl ⟨⟨a0, y0, z0, dy⟩, R0, (hd y0 z0 dy).1, (hd y0 z0 dy).2, trivial⟩⟩
    obtain ⟨N, y, r⟩ := L
    cases r with
    | inl ok => exact ⟨N, y, Or.inl ok⟩
    | inr F => exact ⟨N, y, Or.inr (Or.inl F)⟩

end Found.Pnp1628

#print axioms Found.Pnp1628.c12_acc
