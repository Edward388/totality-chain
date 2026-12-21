/-
  T330 piece 2154. found/Pnp2154 -- the front test dispatched on its head bits (route (a)-2, concrete
  checker H10 step (v), part (E6) F). The test name z2 is read by dZ3 (Pnp2118): head bits 1 0 give the
  last-toucher test, 1 1 the cone test, anything else the header test. frontV vH vL vC z2 is the value by
  these three cases, and chk_front shows chkT (dZ3 M z2) is frontV of the three branch values. front_run
  takes the head gadget (HeadAt, Pnp2116) and, for each branch, a run from its entry to Acc or Rej given as
  a hypothesis (the concrete branches are Pnp2152, Pnp2130 and Pnp2148), and shows the run from o ends at
  tB (frontV ...) Acc Rej, within 12 B + 30 plus the largest branch bound, and on Acc the final state
  satisfies the common post condition.

  frontV, chk_front, front_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2153
import found.Pnp2152
import found.Pnp2118
import found.Pnp2116

namespace Found.Pnp2154

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (Keep incL)
open Found.Pnp2114 (Pos)
open Found.Pnp2108 (ZT chkT)
open Found.Pnp2118 (dZ3)
open Found.Pnp2123 (tB)
open Found.Pnp2116 (HeadAt head_two head_hdr)

/-- The front value by the three cases of the head bits. -/
def frontV (vH : Bool) (vL vC : List Bool -> Bool) : List Bool -> Bool
  | [] => vH
  | false :: _ => vH
  | true :: [] => vH
  | true :: false :: z => vL z
  | true :: true :: z => vC z

theorem chk_front (xs : List (List Bool)) (k : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool)
    (s W K N nJ M : Nat) : forall z2 : List Bool,
    chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 M z2) = frontV (chkT xs k psK Ps Wps ps pj s W K N nJ ZT.hdr)
      (fun z => chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 M (true :: false :: z)))
      (fun z => chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 M (true :: true :: z))) z2
  | [] => rfl
  | false :: _ => rfl
  | true :: [] => rfl
  | true :: false :: _ => rfl
  | true :: true :: _ => rfl

theorem front_run (xs : List (List Bool)) (q : List IIns) (o k2 p t H oL oC Acc Rej : Nat) (he : HeadAt q o k2 p t H oL oC)
    (hpt : Nat.beq p t = false) (Post : (Nat -> List Bool) -> Prop) (vH : Bool) (vL vC : List Bool -> Bool) (KH KL KC B : Nat)
    (x : Nat -> List Bool) (l : List Bool)
    (bH : forall y : Nat -> List Bool, Keep p t x y -> y t = [] ->
      Exists fun N => Exists fun y' => N <= KH /\ IRuns xs q N H y (tB vH Acc Rej) y' /\ (vH = true -> Post y'))
    (bL : forall (z : List Bool) (y : Nat -> List Bool), Keep p t x y -> y t = [] -> y p = incL (incL l) ->
      Pos xs k2 (binV (incL (incL l))) z -> (incL (incL l)).length <= B ->
      Exists fun N => Exists fun y' => N <= KL /\ IRuns xs q N oL y (tB (vL z) Acc Rej) y' /\ (vL z = true -> Post y'))
    (bC : forall (z : List Bool) (y : Nat -> List Bool), Keep p t x y -> y t = [] -> y p = incL (incL l) ->
      Pos xs k2 (binV (incL (incL l))) z -> (incL (incL l)).length <= B ->
      Exists fun N => Exists fun y' => N <= KC /\ IRuns xs q N oC y (tB (vC z) Acc Rej) y' /\ (vC z = true -> Post y'))
    (hp : x p = l) (ht : x t = []) (z2 : List Bool) (hP : Pos xs k2 (binV l) z2) (hB : l.length + 2 <= B) :
    Exists fun N => Exists fun y => N <= 12 * B + 30 + (KH + (KL + KC)) /\
      IRuns xs q N o x (tB (frontV vH vL vC z2) Acc Rej) y /\ (frontV vH vL vC z2 = true -> Post y) := by
  have hdr : (z2 = [] \/ (Exists fun z => z2 = false :: z) \/ z2 = [true]) ->
      Exists fun N => Exists fun y => N <= 12 * B + 30 + (KH + (KL + KC)) /\
        IRuns xs q N o x (tB vH Acc Rej) y /\ (vH = true -> Post y) := by
    intro hz
    obtain ⟨N1, y1, b1, R1, t1, k1⟩ := head_hdr xs q o k2 p t H oL oC he hpt B z2 x l hp ht hP hB hz
    obtain ⟨N2, y2, b2, R2, P2⟩ := bH y1 k1 t1
    exact ⟨N1 + N2, y2, Nat.add_le_add b1 (Nat.le_trans b2 (Nat.le_add_right _ _)), iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, P2⟩
  cases z2 with
  | nil => exact hdr (Or.inl rfl)
  | cons b z =>
    cases b with
    | false => exact hdr (Or.inr (Or.inl ⟨z, rfl⟩))
    | true =>
      cases z with
      | nil => exact hdr (Or.inr (Or.inr rfl))
      | cons c z =>
        obtain ⟨N1, y1, b1, R1, p1, P1, L1, t1, k1⟩ := head_two xs q o k2 p t H oL oC he hpt B c z x l hp ht hP hB
        cases c with
        | false =>
          obtain ⟨N2, y2, b2, R2, P2⟩ := bL z y1 k1 t1 p1 P1 L1
          exact ⟨N1 + N2, y2, Nat.add_le_add b1 (Nat.le_trans b2 (Nat.le_trans (Nat.le_add_right KL KC) (Nat.le_add_left _ KH))),
            iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, P2⟩
        | true =>
          obtain ⟨N2, y2, b2, R2, P2⟩ := bC z y1 k1 t1 p1 P1 L1
          exact ⟨N1 + N2, y2, Nat.add_le_add b1 (Nat.le_trans b2 (Nat.le_trans (Nat.le_add_left KC KL) (Nat.le_add_left _ KH))),
            iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, P2⟩

end Found.Pnp2154

#print axioms Found.Pnp2154.frontV
#print axioms Found.Pnp2154.chk_front
#print axioms Found.Pnp2154.front_run
