/-
  T330 piece 1546. found/Pnp1546 -- the skeleton entry check on the window block (route (a)-2,
  PNP_MAP note 91 progress 179, step (c2-c)): after the goal block item (item_runS, Pnp1532) the
  window block WReady R W s jv (Pnp1432) on the base R + 24 holds the W supply, the node number jv and
  the s supply in exactly the places the entry check (Pnp1539-Pnp1543) reads, with the other block
  registers empty. ski_ready: WReady gives the start invariant SkI on the base R + 24; ready_ski: the
  end invariant gives WReady back, with every register outside the block as before.

  ski_ready, ready_ski.
    * ski_ready, ready_ski.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1543
import found.Pnp1432

namespace Found.Pnp1546

open Found.Pnp1432 (WReady)
open Found.Pnp1543 (SkI)

/-- The start invariant of the entry check from the window block. -/
theorem ski_ready (xs : List (List Bool)) (k R s W : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool) (jv : List Bool)
    (y : Nat -> List Bool) (h : WReady R W s jv y) : SkI xs k (R + 24) s W ps0 ps1 ps2 ps3 jv y 0 y := by
  refine ⟨fun r' h0 => absurd h0 (Nat.not_lt_zero r'), ?_⟩
  exact ⟨h.lo 1 rfl rfl rfl rfl rfl, h.lo 2 rfl rfl rfl rfl rfl, h.lo 3 rfl rfl rfl rfl rfl,
    h.lo 4 rfl rfl rfl rfl rfl, h.v5, h.v6, h.lo 7 rfl rfl rfl rfl rfl, h.lo 8 rfl rfl rfl rfl rfl, h.v12,
    h.lo 13 rfl rfl rfl rfl rfl, h.lo 14 rfl rfl rfl rfl rfl, h.lo 15 rfl rfl rfl rfl rfl,
    h.mid 16 rfl rfl, h.mid 17 rfl rfl, h.mid 18 rfl rfl, h.mid 19 rfl rfl, h.mid 20 rfl rfl, h.mid 21 rfl rfl,
    h.mid 22 rfl rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- The end invariant gives the window block back. -/
theorem ready_ski (xs : List (List Bool)) (k R s W K : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool) (jv : List Bool)
    (x y : Nat -> List Bool) (hx : WReady R W s jv x) (hI : SkI xs k (R + 24) s W ps0 ps1 ps2 ps3 jv x K y) :
    WReady R W s jv y /\ forall i, i < R + 24 \/ R + 24 + 23 <= i -> y i = x i := by
  obtain ⟨_, y1, y2, y3, y4, y5, y6, y7, y8, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y9, y10, y11, fr⟩ := hI
  have hi : forall c, Nat.ble 23 c = true -> y (R + 24 + c) = x (R + 24 + c) := fun c hc =>
    fr _ (Or.inr (Nat.add_le_add_left (Nat.le_of_ble_eq_true hc) _))
  have e1 := (hx.lo 1 rfl rfl rfl rfl rfl).symm
  have e2 := (hx.lo 2 rfl rfl rfl rfl rfl).symm
  have e3 := (hx.lo 3 rfl rfl rfl rfl rfl).symm
  have e4 := (hx.lo 4 rfl rfl rfl rfl rfl).symm
  have e7 := (hx.lo 7 rfl rfl rfl rfl rfl).symm
  have e8 := (hx.lo 8 rfl rfl rfl rfl rfl).symm
  have e13 := (hx.lo 13 rfl rfl rfl rfl rfl).symm
  have e14 := (hx.lo 14 rfl rfl rfl rfl rfl).symm
  have e15 := (hx.lo 15 rfl rfl rfl rfl rfl).symm
  have blk : forall c, 1 <= c -> Nat.ble (c + 1) 23 = true -> y (R + 24 + c) = x (R + 24 + c) := fun c h1 h23 =>
    match c, h1, h23 with
    | 1, _, _ => y1.trans e1
    | 2, _, _ => y2.trans e2
    | 3, _, _ => y3.trans e3
    | 4, _, _ => y4.trans e4
    | 5, _, _ => y5.trans hx.v5.symm
    | 6, _, _ => y6.trans hx.v6.symm
    | 7, _, _ => y7.trans e7
    | 8, _, _ => y8.trans e8
    | 9, _, _ => y9
    | 10, _, _ => y10
    | 11, _, _ => y11
    | 12, _, _ => y12.trans hx.v12.symm
    | 13, _, _ => y13.trans e13
    | 14, _, _ => y14.trans e14
    | 15, _, _ => y15.trans e15
    | 16, _, _ => y16.trans (hx.mid 16 rfl rfl).symm
    | 17, _, _ => y17.trans (hx.mid 17 rfl rfl).symm
    | 18, _, _ => y18.trans (hx.mid 18 rfl rfl).symm
    | 19, _, _ => y19.trans (hx.mid 19 rfl rfl).symm
    | 20, _, _ => y20.trans (hx.mid 20 rfl rfl).symm
    | 21, _, _ => y21.trans (hx.mid 21 rfl rfl).symm
    | 22, _, _ => y22.trans (hx.mid 22 rfl rfl).symm
    | 0, h1, _ => absurd h1 (Nat.not_succ_le_zero 0)
    | c + 23, _, h23 => absurd (Nat.le_of_ble_eq_true h23) (Nat.not_succ_le_self 23 |> fun h => fun h' =>
        h (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 23 c)) h'))
  have all : forall c, 1 <= c -> y (R + 24 + c) = x (R + 24 + c) := fun c h1 => by
    cases h : Nat.ble (c + 1) 23 with
    | true => exact blk c h1 h
    | false =>
      apply hi c
      cases h' : Nat.ble 23 c with
      | true => rfl
      | false =>
        have a := Nat.gt_of_not_le (fun t => by rw [Nat.ble_eq_true_of_le t] at h'; exact nomatch h')
        have b : c + 1 <= 23 := a
        rw [Nat.ble_eq_true_of_le b] at h
        exact nomatch h
  refine ⟨⟨(all 5 (Nat.le_of_ble_eq_true rfl)).trans hx.v5, (all 6 (Nat.le_of_ble_eq_true rfl)).trans hx.v6,
    (all 12 (Nat.le_of_ble_eq_true rfl)).trans hx.v12,
    fun c h1 h16 h5 h6 h12 => (all c (Nat.le_of_ble_eq_true h1)).trans (hx.lo c h1 h16 h5 h6 h12),
    fun c h16 h63 => (all c (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true h16))).trans (hx.mid c h16 h63),
    (all 63 (Nat.le_of_ble_eq_true rfl)).trans hx.g63, (all 64 (Nat.le_of_ble_eq_true rfl)).trans hx.g64,
    (all 65 (Nat.le_of_ble_eq_true rfl)).trans hx.g65, (all 66 (Nat.le_of_ble_eq_true rfl)).trans hx.g66,
    (all 67 (Nat.le_of_ble_eq_true rfl)).trans hx.g67⟩, fr⟩

end Found.Pnp1546

#print axioms Found.Pnp1546.ski_ready
#print axioms Found.Pnp1546.ready_ski
