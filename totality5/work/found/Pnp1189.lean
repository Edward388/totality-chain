/-
  T330 piece 1189. found/Pnp1189 -- the failing nested loops with a step bound (route (a)-2,
  PNP_MAP note 91 progress 14, step (s4b): the nested loops of Pnp1181, when the budget e is below
  sp m, reach Fail within Af m e + Bf m steps (Af 0 = 4, Af (k + 1) = Af k + Kn k + 7, Bf 0 = 3,
  Bf (k + 1) = Bf k + 4) and keep every register outside the level registers and L).

  Af, Bf, OutN, outN_L, nest_failB.
    * Af, Bf, OutN; outN_L, nest_failB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1188
import found.Pnp1181

namespace Found.Pnp1189

open Found.Pnp774 (IIns)
open Found.Pnp1181 (NestAt sp Kn Inv Dist inv_keep dist_L dist_0 nest_spend)
open Found.Pnp1187 (SpendFailB cons_spendFailB)
open Found.Pnp1188 (outer_spendFailB)

def Af : Nat -> Nat
  | 0 => 4
  | k + 1 => Af k + Kn k + 2 + 5

def Bf : Nat -> Nat
  | 0 => 3
  | k + 1 => Bf k + 4

/-- Registers outside the levels up to m and outside L. -/
def OutN (u v : Nat -> Nat) (L : Nat) : Nat -> Nat -> Prop
  | 0, j => Nat.beq j (u 0) = false /\ Nat.beq j (v 0) = false /\ Nat.beq j L = false
  | k + 1, j => OutN u v L k j /\ Nat.beq j (u (k + 1)) = false /\ Nat.beq j (v (k + 1)) = false

theorem outN_L (u v : Nat -> Nat) (L : Nat) : forall k j, OutN u v L k j -> Nat.beq j L = false
  | 0, _, h => h.2.2
  | k + 1, j, h => outN_L u v L k j h.1

section
variable (xs : List (List Bool)) (q : List IIns) (L Fail : Nat) (u v : Nat -> Nat) (T Z : Nat)

theorem nest_failB : forall (m o Ok : Nat), NestAt q L Fail u v o m Ok -> Dist u v L m ->
    SpendFailB xs q o Fail L (sp T Z m) (Af m) (Bf m) (Inv u v T Z m) (OutN u v L m)
  | 0, o, Ok, h, d => fun x e hP hL he => by
    obtain ⟨N, y, b, R, k⟩ := cons_spendFailB xs q o (u 0) (v 0) L Fail Ok h d.1 d.2.1 d.2.2 T x e hP hL he
    exact ⟨N, y, b, R, fun j hj => k j hj⟩
  | m + 1, o, Ok, h, d => by
    have ih1 := (nest_spend xs q L Fail u v T Z m (o + 8) (o + 4) h.2 d.2).1
    have ih2 := nest_failB m (o + 8) (o + 4) h.2 d.2
    have hst : forall x x', Inv u v T Z m x ->
        (forall j, Nat.beq j (u (m + 1)) = false -> Nat.beq j (v (m + 1)) = false -> Nat.beq j L = false -> x' j = x j) ->
        Inv u v T Z m x' :=
      inv_keep u v T Z (u (m + 1)) (v (m + 1)) L m (fun j hj => d.1.2.2.2 j hj) (dist_0 u v L m d.2).1
        (dist_0 u v L m d.2).2 (dist_L u v L m d.2)
    have hF := outer_spendFailB xs q o (u (m + 1)) (v (m + 1)) L Fail Ok (o + 8) (sp T Z m) (Kn m) 2 (Af m) (Bf m)
      (Inv u v T Z m) (OutN u v L m) h.1 d.1.1 d.1.2.1 d.1.2.2.1 ih1 ih2 hst (outN_L u v L m) Z
    exact fun x e hP hL he => hF x e ⟨hP.1.1, hP.1.2, hP.2⟩ hL he

end

end Found.Pnp1189

#print axioms Found.Pnp1189.outN_L
#print axioms Found.Pnp1189.nest_failB
