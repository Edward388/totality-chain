/-
  T330 piece 1436. found/Pnp1436 -- loading the start pc of a block (route (a)-2, PNP_MAP note 91
  progress 92, the open item "pc load" of progress 64): the simulation of a block (sim_run of
  Pnp1342, inside blkO_run of Pnp1435) starts from u = onesL cfg.pc. Between blocks u is empty, so
  each item of the list carries a pc field (binary, width W) right after its block number field.
  PcLdAt q o k R u e: one field read (FldsAt of Pnp1336, group R + 13 .. R + 17, field onto R + 19)
  and the binary to unary gadget BUAt of Pnp1323 (R + 19 onto u through R + 20, R + 21). pc_ld: from
  a ready state at P (Ready of Pnp1430) with u empty, it ends at e in a ready state at P + W with the
  same block value, u = onesL (binV (fN xs k P W 0)), and every register outside R .. R + 91 other
  than u as at the start.

  PcLdAt; pc_ld.
    * PcLdAt; pc_ld.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1435

namespace Found.Pnp1436

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1323 (BUAt Dist4 bu_run)
open Found.Pnp1325 (nb)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1430 (fN Ready)

structure PcLdAt (q : List IIns) (o k R u e : Nat) : Prop where
  fl : FldsAt q o k (R + 13) (fun _ => R + 19) 1
  bu : BUAt q (o + 25 * 1) (R + 19) (R + 20) u (R + 21) e

theorem pc_ld (xs : List (List Bool)) (q : List IIns) (o k R u e : Nat) (he : PcLdAt q o k R u e)
    (hu : u < R \/ R + 92 <= u) (W m s P : Nat) (jv : List Bool) (x : Nat -> List Bool)
    (rd : Ready R W m s jv x P) (xu : x u = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x e y /\ Ready R W m s jv y (P + 1 * W) /\
      y u = onesL (binV (fN xs k P W 0)) /\
      forall i, (i < R \/ R + 92 <= i) -> Nat.beq i u = false -> y i = x i := by
  have uR : forall c, c < 92 -> Nat.beq u (R + c) = false /\ Nat.beq (R + c) u = false := fun c hc => by
    cases hu with
    | inl v => exact ⟨nb_lt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c)), nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c))⟩
    | inr v => exact ⟨nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v), nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v)⟩
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  have p0 : binV (x (R + 13 + 3)) = P := rd.pos
  -- 1. read the pc field onto R + 19
  obtain ⟨N1, y1, _, R1, f0, f1, f2, f3, f4, fd, fk⟩ := flds_run xs q o k (R + 13) (fun _ => R + 19) W 1 he.fl
    (fun i j _ hj => by
      show Nat.beq (R + 19) (R + 13 + j) = false
      rw [Nat.add_assoc]
      exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 19)) R))
    (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i))
    (x (R + 13 + 3)) x rd.w13 rd.z14 rd.z15 rfl rd.z17
  have gR : forall c, c < 13 \/ (17 < c /\ c < 92) -> forall j, j <= 4 -> Nat.beq (R + c) (R + 13 + j) = false := fun c hc j hj => by
    rw [Nat.add_assoc]
    cases hc with
    | inl v => exact nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le v (Nat.le_add_right 13 j)) R)
    | inr v => exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) v.1) R)
  have K1 : forall c, c < 13 \/ (17 < c /\ c < 92) -> Nat.beq c 19 = false -> y1 (R + c) = x (R + c) :=
    fun c hc h => fk _ (gR c hc) (fun _ _ => nb R c 19 h)
  have s1 : y1 (R + 19) = fN xs k P W 0 := by
    have t := fd 0 (Nat.le_refl 1)
    rw [p0, rd.z19] at t
    exact t
  have t1 : y1 (R + 20) = [] := (K1 20 (Or.inr ⟨Nat.le_of_ble_eq_true rfl, L 20 rfl⟩) rfl).trans rd.z20
  have v1 : y1 (R + 21) = [] := (K1 21 (Or.inr ⟨Nat.le_of_ble_eq_true rfl, L 21 rfl⟩) rfl).trans rd.z21
  have u1 : y1 u = [] := by
    rw [fk u (fun j hj => by rw [Nat.add_assoc]; exact (uR (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl))).1)
      (fun _ _ => (uR 19 (L 19 rfl)).1)]
    exact xu
  have hd : Dist4 (R + 19) (R + 20) u (R + 21) :=
    ⟨nb R 19 20 rfl, (uR 19 (L 19 rfl)).2, nb R 19 21 rfl, (uR 20 (L 20 rfl)).2, nb R 20 21 rfl, (uR 21 (L 21 rfl)).1⟩
  -- 2. binary to unary onto u
  obtain ⟨N2, y2, _, R2, z19, z20, zu, z21, k2⟩ := bu_run xs q (o + 25 * 1) (R + 19) (R + 20) u (R + 21) e he.bu hd
    (fN xs k P W 0) y1 s1 t1 u1 v1
  have K2 : forall c, c < 92 -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 21 = false ->
      y2 (R + c) = y1 (R + c) := fun c hc a b d => k2 _ (nb R c 19 a) (nb R c 20 b) (uR c hc).2 (nb R c 21 d)
  have RR : forall c, c < 92 -> (c < 13 \/ 17 < c) -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 21 = false ->
      y2 (R + c) = x (R + c) := fun c hc h a b d => (K2 c hc a b d).trans
    (K1 c (by cases h with | inl v => exact Or.inl v | inr v => exact Or.inr ⟨v, hc⟩) a)
  have G : forall j, j <= 4 -> y2 (R + 13 + j) = y1 (R + 13 + j) := fun j hj => by
    have c92 : 13 + j < 92 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)
    have c19 : 13 + j < 19 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)
    rw [Nat.add_assoc]
    exact K2 _ c92 (nb_lt _ _ c19) (nb_lt _ _ (Nat.lt_trans c19 (Nat.le_of_ble_eq_true rfl)))
      (nb_lt _ _ (Nat.lt_trans c19 (Nat.le_of_ble_eq_true rfl)))
  have le4 : forall j, Nat.ble j 4 = true -> j <= 4 := fun j h => Nat.le_of_ble_eq_true h
  have VV : forall c, c < 68 -> y2 (R + 24 + c) = x (R + 24 + c) := fun c hc => by
    have e : R + 24 + c = R + (24 + c) := Nat.add_assoc R 24 c
    have c24 : 21 < 24 + c := Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right 24 c)
    rw [e]
    exact RR (24 + c) (Nat.add_lt_add_left hc 24) (Or.inr (Nat.lt_trans (Nat.le_of_ble_eq_true rfl) c24))
      (nb_gt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true rfl) c24)) (nb_gt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true rfl) c24))
      (nb_gt _ _ c24)
  have l68 : forall c, Nat.ble (c + 1) 68 = true -> c < 68 := fun c h => Nat.le_of_ble_eq_true h
  refine ⟨_, y2, iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2, ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun c a b d f g => ?_, fun c a b => ?_, ?_, ?_, ?_, ?_, ?_⟩, zu, ?_⟩
  · have c12 : j < 13 := Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl)
    exact (RR j (Nat.lt_trans c12 (Nat.le_of_ble_eq_true rfl)) (Or.inl c12) (nb_lt _ _ (Nat.lt_trans c12 (Nat.le_of_ble_eq_true rfl)))
      (nb_lt _ _ (Nat.lt_trans c12 (Nat.le_of_ble_eq_true rfl))) (nb_lt _ _ (Nat.lt_trans c12 (Nat.le_of_ble_eq_true rfl)))).trans (rd.z j hj)
  · exact (RR 12 (L 12 rfl) (Or.inl (Nat.le_of_ble_eq_true rfl)) rfl rfl rfl).trans rd.m12
  · exact (G 0 (le4 0 rfl)).trans f0
  · exact (G 1 (le4 1 rfl)).trans f1
  · exact (G 2 (le4 2 rfl)).trans f2
  · show binV (y2 (R + 13 + 3)) = P + 1 * W
    rw [G 3 (le4 3 rfl), f3, p0]
  · exact (G 4 (le4 4 rfl)).trans f4
  · exact (RR 18 (L 18 rfl) (Or.inr (Nat.le_of_ble_eq_true rfl)) rfl rfl rfl).trans rd.w18
  · exact z19
  · exact z20
  · exact z21
  · exact (RR 22 (L 22 rfl) (Or.inr (Nat.le_of_ble_eq_true rfl)) rfl rfl rfl).trans rd.z22
  · exact (RR 23 (L 23 rfl) (Or.inr (Nat.le_of_ble_eq_true rfl)) rfl rfl rfl).trans rd.j23
  · exact (VV 5 (l68 5 rfl)).trans rd.v5
  · exact (VV 6 (l68 6 rfl)).trans rd.v6
  · exact (VV 12 (l68 12 rfl)).trans rd.v12
  · exact (VV c (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl))).trans (rd.lo c a b d f g)
  · exact (VV c (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl))).trans (rd.mid c a b)
  · exact (VV 63 (l68 63 rfl)).trans rd.g63
  · exact (VV 64 (l68 64 rfl)).trans rd.g64
  · exact (VV 65 (l68 65 rfl)).trans rd.g65
  · exact (VV 66 (l68 66 rfl)).trans rd.g66
  · exact (VV 67 (l68 67 rfl)).trans rd.g67
  · intro i hi hiu
    have o92 : forall c, c < 92 -> Nat.beq i (R + c) = false := fun c hc => by
      cases hi with
      | inl v => exact nb_lt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c))
      | inr v => exact nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v)
    rw [k2 i (o92 19 (L 19 rfl)) (o92 20 (L 20 rfl)) hiu (o92 21 (L 21 rfl)),
      fk i (fun j hj => by rw [Nat.add_assoc]; exact o92 (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)))
        (fun _ _ => o92 19 (L 19 rfl))]

end Found.Pnp1436

#print axioms Found.Pnp1436.pc_ld
