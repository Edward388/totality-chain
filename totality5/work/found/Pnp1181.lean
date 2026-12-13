/-
  T330 piece 1181. found/Pnp1181 -- nested spending loops (route (a)-2, PNP_MAP note 91 progress 13,
  step (s4b): NestAt q o m L Fail Ok u v puts the block of Pnp1175 over u 0 (with save register
  v 0) at o + 8 m and, for each level k + 1 <= m, the outer loop of Pnp1177 over u (k + 1) (save
  v (k + 1)) at o + 8 (m - k - 1) around it. With u 0 = T ones and u k = Z ones for k >= 1, the
  block spends sp m from the budget L with sp 0 = T and sp (k + 1) = Z (sp k + 1), within
  K m sp m + 2 steps with K m = 7 + 10 m, and reaches Fail when L is short).

  NestAt, sp, Kn, Inv, Dist, inv_keep, dist_L, nest_spend.
    * NestAt, sp, Kn, Inv, Dist; inv_keep, dist_L, dist_0, nest_spend.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1177

namespace Found.Pnp1181

open Found.Pnp774 (IIns)
open Found.Pnp810 (trs)
open Found.Pnp1175 (ConsAt)
open Found.Pnp1176 (SpendOK SpendFail cons_spendOK cons_spendFail)
open Found.Pnp1177 (OuterAt outer_spendOK outer_spendFail)

def NestAt (q : List IIns) (L Fail : Nat) (u v : Nat -> Nat) : Nat -> Nat -> Nat -> Prop
  | o, 0, Ok => ConsAt q o (u 0) (v 0) L Fail Ok
  | o, m + 1, Ok => OuterAt q o (u (m + 1)) (v (m + 1)) L Fail Ok (o + 8) /\ NestAt q L Fail u v (o + 8) m (o + 4)

def sp (T Z : Nat) : Nat -> Nat
  | 0 => T
  | k + 1 => Z * (sp T Z k + 1)

def Kn : Nat -> Nat
  | 0 => 7
  | k + 1 => Kn k + 2 + 8

/-- The registers of the levels up to m hold their values and the save registers are empty. -/
def Inv (u v : Nat -> Nat) (T Z : Nat) : Nat -> (Nat -> List Bool) -> Prop
  | 0, x => x (u 0) = trs T /\ x (v 0) = []
  | k + 1, x => (x (u (k + 1)) = trs Z /\ x (v (k + 1)) = []) /\ Inv u v T Z k x

/-- Distinct registers: each level's u and v differ from L, from each other, and from every lower level's. -/
def Dist (u v : Nat -> Nat) (L : Nat) : Nat -> Prop
  | 0 => Nat.beq (u 0) (v 0) = false /\ Nat.beq (u 0) L = false /\ Nat.beq (v 0) L = false
  | k + 1 => (Nat.beq (u (k + 1)) (v (k + 1)) = false /\ Nat.beq (u (k + 1)) L = false /\ Nat.beq (v (k + 1)) L = false /\
      forall j, j <= k -> (Nat.beq (u j) (u (k + 1)) = false /\ Nat.beq (u j) (v (k + 1)) = false /\
        Nat.beq (v j) (u (k + 1)) = false /\ Nat.beq (v j) (v (k + 1)) = false)) /\ Dist u v L k

/-- Inv k is kept by changes outside the registers of the levels up to k. -/
theorem inv_keep (u v : Nat -> Nat) (T Z a b L : Nat) : forall k, (forall j, j <= k ->
    (Nat.beq (u j) a = false /\ Nat.beq (u j) b = false /\ Nat.beq (v j) a = false /\ Nat.beq (v j) b = false)) ->
    Nat.beq (u 0) L = false -> Nat.beq (v 0) L = false -> (forall j, j <= k -> Nat.beq (u j) L = false /\ Nat.beq (v j) L = false) ->
    forall x x', Inv u v T Z k x ->
      (forall j, Nat.beq j a = false -> Nat.beq j b = false -> Nat.beq j L = false -> x' j = x j) -> Inv u v T Z k x'
  | 0, hd, _, _, hL, x, x', hi, hk => by
    have d := hd 0 (Nat.le_refl 0)
    have l := hL 0 (Nat.le_refl 0)
    exact ⟨(hk (u 0) d.1 d.2.1 l.1).trans hi.1, (hk (v 0) d.2.2.1 d.2.2.2 l.2).trans hi.2⟩
  | k + 1, hd, h0, h1, hL, x, x', hi, hk => by
    have d := hd (k + 1) (Nat.le_refl _)
    have l := hL (k + 1) (Nat.le_refl _)
    refine ⟨⟨(hk _ d.1 d.2.1 l.1).trans hi.1.1, (hk _ d.2.2.1 d.2.2.2 l.2).trans hi.1.2⟩, ?_⟩
    exact inv_keep u v T Z a b L k (fun j hj => hd j (Nat.le_succ_of_le hj)) h0 h1
      (fun j hj => hL j (Nat.le_succ_of_le hj)) x x' hi.2 hk

theorem dist_L (u v : Nat -> Nat) (L : Nat) : forall m, Dist u v L m ->
    forall j, j <= m -> Nat.beq (u j) L = false /\ Nat.beq (v j) L = false
  | 0, d, j, hj => by
    have e : j = 0 := Nat.le_antisymm hj (Nat.zero_le j)
    rw [e]; exact ⟨d.2.1, d.2.2⟩
  | m + 1, d, j, hj => by
    cases Nat.lt_or_ge j (m + 1) with
    | inl lt => exact dist_L u v L m d.2 j (Nat.le_of_lt_succ lt)
    | inr ge =>
      have e : j = m + 1 := Nat.le_antisymm hj ge
      rw [e]; exact ⟨d.1.2.1, d.1.2.2.1⟩

theorem dist_0 (u v : Nat -> Nat) (L : Nat) : forall m, Dist u v L m -> Nat.beq (u 0) L = false /\ Nat.beq (v 0) L = false :=
  fun m d => dist_L u v L m d 0 (Nat.zero_le m)

section
variable (xs : List (List Bool)) (q : List IIns) (L Fail : Nat) (u v : Nat -> Nat) (T Z : Nat)

theorem nest_spend : forall (m o Ok : Nat), NestAt q L Fail u v o m Ok -> Dist u v L m ->
    SpendOK xs q o Ok L (sp T Z m) (Kn m) 2 (Inv u v T Z m) /\ SpendFail xs q o Fail L (sp T Z m) (Inv u v T Z m)
  | 0, o, Ok, h, d => ⟨cons_spendOK xs q o (u 0) (v 0) L Fail Ok h d.1 d.2.1 d.2.2 T,
      cons_spendFail xs q o (u 0) (v 0) L Fail Ok h d.1 d.2.1 d.2.2 T⟩
  | m + 1, o, Ok, h, d => by
    obtain ⟨ih1, ih2⟩ := nest_spend m (o + 8) (o + 4) h.2 d.2
    have hst : forall x x', Inv u v T Z m x ->
        (forall j, Nat.beq j (u (m + 1)) = false -> Nat.beq j (v (m + 1)) = false -> Nat.beq j L = false -> x' j = x j) ->
        Inv u v T Z m x' :=
      inv_keep u v T Z (u (m + 1)) (v (m + 1)) L m (fun j hj => d.1.2.2.2 j hj) (dist_0 u v L m d.2).1
        (dist_0 u v L m d.2).2 (dist_L u v L m d.2)
    have hO := outer_spendOK xs q o (u (m + 1)) (v (m + 1)) L Fail Ok (o + 8) (sp T Z m) (Kn m) 2 (Inv u v T Z m) h.1
      d.1.1 d.1.2.1 d.1.2.2.1 ih1 hst Z
    have hF := outer_spendFail xs q o (u (m + 1)) (v (m + 1)) L Fail Ok (o + 8) (sp T Z m) (Kn m) 2 (Inv u v T Z m) h.1
      d.1.1 d.1.2.1 d.1.2.2.1 ih1 ih2 hst Z
    exact ⟨fun x e hP hL => hO x e ⟨hP.1.1, hP.1.2, hP.2⟩ hL, fun x e hP hL he => hF x e ⟨hP.1.1, hP.1.2, hP.2⟩ hL he⟩

end

end Found.Pnp1181

#print axioms Found.Pnp1181.inv_keep
#print axioms Found.Pnp1181.dist_L
#print axioms Found.Pnp1181.dist_0
#print axioms Found.Pnp1181.nest_spend
