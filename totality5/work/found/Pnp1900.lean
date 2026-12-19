/-
  T330 piece 1900. found/Pnp1900 -- the goal list read from the y copy (route (a)-2, PNP_MAP note 91
  progress 564, completeness step H9d1e25-9q): the goal list jAny (Pnp1466) of the first n entries
  reads, for i < n, the W bits at P + i W of string k. When P + n W <= Y, every such read lies below
  Y, so two witness lists that agree below Y (AgB, Pnp1880) have the same entries (jE_agr) and the
  same goal list (jAny_agr). So the goal list of the honest witness string can be fixed from the y
  copy before the items are placed (PNP_MAP progress 563).

  jE_agr, jAny_agr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1880

namespace Found.Pnp1900

set_option autoImplicit false

open Found.Pnp1446 (jE)
open Found.Pnp1466 (jAny)

theorem add_succ_mul (P n W : Nat) : P + n * W + W = P + (n + 1) * W := by
  rw [Nat.succ_mul, Nat.add_assoc]

theorem jE_agr (xs xs' : List (List Bool)) (k Y : Nat) (hA : Found.Pnp1880.AgB xs xs' k Y) (P W i : Nat)
    (h : P + (i + 1) * W <= Y) : jE xs k P W i = jE xs' k P W i := by
  show Found.Pnp1289.rdL xs k (P + i * W) W [] = Found.Pnp1289.rdL xs' k (P + i * W) W []
  apply Found.Pnp1880.rdL_agr xs xs' k Y hA
  rw [add_succ_mul]
  exact h

theorem le_step (P n W Y : Nat) (h : P + (n + 1) * W <= Y) : P + n * W <= Y :=
  Nat.le_trans (Nat.le_add_right (P + n * W) W) ((add_succ_mul P n W).symm ▸ h)

theorem jAny_agr (xs xs' : List (List Bool)) (k Y : Nat) (hA : Found.Pnp1880.AgB xs xs' k Y) (P W : Nat) :
    forall n, P + n * W <= Y -> forall u, jAny xs k P W n u = jAny xs' k P W n u
  | 0, _, _ => rfl
  | n + 1, h, u => by
    show (jAny xs k P W n u || Nat.beq (Found.Pnp774.binV (jE xs k P W n)) u) =
      (jAny xs' k P W n u || Nat.beq (Found.Pnp774.binV (jE xs' k P W n)) u)
    rw [jAny_agr xs xs' k Y hA P W n (le_step P n W Y h) u, jE_agr xs xs' k Y hA P W n h]

end Found.Pnp1900

#print axioms Found.Pnp1900.add_succ_mul
#print axioms Found.Pnp1900.jE_agr
#print axioms Found.Pnp1900.le_step
#print axioms Found.Pnp1900.jAny_agr
