/-
  T330 piece 2150. found/Pnp2150 -- a list of zero fields (route (a)-2, concrete checker H10 step (v),
  part (E6) F3). An item is the constant bits ps of an address, a supply register S and the field width w.
  ZListAt lays out one zero test (ZFAt, Pnp2149) per item, each passing on to the next and all failing to
  Nn; the last passes to Y. allZ is the conjunction of the item tests. zl_run: the run ends at
  tB (allZ l) Y Nn within zlB l steps, and when all fields are zero every register is as it was.

  ZIt, allZ, ZListAt, SupOk, DisOk, zlB, zl_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2149

namespace Found.Pnp2150

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1354 (allF)
open Found.Pnp2123 (tB)
open Found.Pnp2149 (ZFAt zfB zf_run)

/-- An item: address bits, supply register, width. -/
abbrev ZIt := Prod (List Bool) (Prod Nat Nat)

def allZ (xs : List (List Bool)) (k : Nat) : List ZIt -> Bool
  | [] => true
  | it :: l => allF (rdL xs k (binV (rA it.1 [])) it.2.2 []) && allZ xs k l

def ZListAt (q : List IIns) (k G D Y Nn : Nat) : List ZIt -> Nat -> Prop
  | [], o => o = Y
  | it :: l, o => Exists fun o' => ZFAt q o k it.2.1 G D it.1 o' Nn /\ ZListAt q k G D Y Nn l o'

def SupOk (x : Nat -> List Bool) : List ZIt -> Prop
  | [] => True
  | it :: l => x it.2.1 = onesL it.2.2 /\ SupOk x l

def DisOk (G D : Nat) : List ZIt -> Prop
  | [] => True
  | it :: l => (Nat.beq it.2.1 D = false /\ forall j, 1 <= j -> j <= 4 -> Nat.beq it.2.1 (G + j) = false) /\ DisOk G D l

def zlB : List ZIt -> Nat
  | [] => 0
  | it :: l => zfB it.1.length it.2.2 + zlB l

theorem sup_congr (x y : Nat -> List Bool) (e : forall i, y i = x i) : forall l : List ZIt, SupOk x l -> SupOk y l
  | [], _ => trivial
  | _ :: l, h => ⟨by rw [e]; exact h.1, sup_congr x y e l h.2⟩

theorem zl_run (xs : List (List Bool)) (q : List IIns) (k G D Y Nn : Nat)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false) :
    forall (l : List ZIt) (o : Nat) (x : Nat -> List Bool), ZListAt q k G D Y Nn l o -> SupOk x l -> DisOk G D l ->
      x (G + 1) = [] -> x (G + 2) = [] -> x (G + 3) = [] -> x (G + 4) = [] -> x D = [] ->
      Exists fun N => Exists fun y => N <= zlB l /\ IRuns xs q N o x (tB (allZ xs k l) Y Nn) y /\
        (allZ xs k l = true -> forall i, y i = x i)
  | [], o, x, hl, _, _, _, _, _, _, _ => by
    have e : o = Y := hl
    rw [e]
    exact ⟨0, x, Nat.le_refl 0, ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  | it :: l, o, x, hl, hs, hd, h1, h2, h3, h4, h0 => by
    obtain ⟨o', hz, hr⟩ := hl
    show Exists fun N => Exists fun y => N <= zfB it.1.length it.2.2 + zlB l /\
      IRuns xs q N o x (tB (allF (rdL xs k (binV (rA it.1 [])) it.2.2 []) && allZ xs k l) Y Nn) y /\
      ((allF (rdL xs k (binV (rA it.1 [])) it.2.2 []) && allZ xs k l) = true -> forall i, y i = x i)
    obtain ⟨N1, y1, b1, R1, e1⟩ := zf_run xs q o k it.2.1 G D it.1 o' Nn hz hD hd.1.1 hd.1.2 it.2.2 x hs.1 h1 h2 h3 h4 h0
    cases c : allF (rdL xs k (binV (rA it.1 [])) it.2.2 []) with
    | false =>
      rw [c] at R1
      exact ⟨N1, y1, Nat.le_trans b1 (Nat.le_add_right _ _), R1, fun h => Bool.noConfusion h⟩
    | true =>
      rw [c] at R1
      have f1 := e1 c
      obtain ⟨N2, y2, b2, R2, e2⟩ := zl_run xs q k G D Y Nn hD l o' y1 hr (sup_congr x y1 f1 l hs.2) hd.2
        (by rw [f1]; exact h1) (by rw [f1]; exact h2) (by rw [f1]; exact h3) (by rw [f1]; exact h4) (by rw [f1]; exact h0)
      refine ⟨N1 + N2, y2, Nat.add_le_add b1 b2, ?_, fun h => fun i => by rw [e2 h i, f1 i]⟩
      exact iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2

end Found.Pnp2150

#print axioms Found.Pnp2150.sup_congr
#print axioms Found.Pnp2150.zl_run
