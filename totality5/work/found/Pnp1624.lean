/-
  T330 piece 1624. found/Pnp1624 -- one check after another (route (a)-2, PNP_MAP note 91 progress
  265): a first check from o either leaves to one of two reject exits or passes to E with a fact A and
  a state fact Pre on its end state; a second check started at E from any state with Pre either leaves
  to the reject exit or passes to E2 with facts B (on its start state) and C (on both states) -- the
  shape of check (C2), c2_runo (Pnp1602). Then the two together from o either leave to a reject exit
  or pass to E2 with A, B and C on some middle state (seq_chk). With Pre the ready state carried by
  check (C1) (c1_runR, Pnp1622, rdy_keep of Pnp1623) this joins checks (C1) and (C2).

  seq_chk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp799

namespace Found.Pnp1624

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)

theorem seq_chk (xs : List (List Bool)) (q : List IIns) (o E E2 Nn Nn2 : Nat) (x : Nat -> List Bool)
    (A : Prop) (Pre : (Nat -> List Bool) -> Prop)
    (h1 : Exists fun N => Exists fun y =>
      (A /\ IRuns xs q N o x E y /\ Pre y) \/ IRuns xs q N o x Nn y \/ IRuns xs q N o x Nn2 y)
    (B : (Nat -> List Bool) -> Prop) (C : (Nat -> List Bool) -> (Nat -> List Bool) -> Prop)
    (h2 : forall y, Pre y -> Exists fun N => Exists fun z =>
      (B y /\ IRuns xs q N E y E2 z /\ C y z) \/ IRuns xs q N E y Nn z) :
    Exists fun N => Exists fun z =>
      (A /\ (Exists fun y => Pre y /\ B y /\ C y z) /\ IRuns xs q N o x E2 z) \/
      IRuns xs q N o x Nn z \/ IRuns xs q N o x Nn2 z := by
  obtain ⟨N1, y, r1⟩ := h1
  cases r1 with
  | inr F => exact ⟨N1, y, Or.inr F⟩
  | inl P1 =>
    obtain ⟨a, R1, py⟩ := P1
    obtain ⟨N2, z, r2⟩ := h2 y py
    cases r2 with
    | inr F2 => exact ⟨N1 + N2, z, Or.inr (Or.inl (iruns_seq xs q N1 N2 o E Nn x y z R1 F2))⟩
    | inl P2 => exact ⟨N1 + N2, z, Or.inl ⟨a, ⟨y, py, P2.1, P2.2.2⟩, iruns_seq xs q N1 N2 o E E2 x y z R1 P2.2.1⟩⟩

end Found.Pnp1624

#print axioms Found.Pnp1624.seq_chk
