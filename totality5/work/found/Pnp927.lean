/-
  T330 piece 927. found/Pnp927 -- the register map of the universal verifier (route (a)-2, route
  R1: the record read of Pnp870 and the fetch and replay of Pnp924 share one register file; with
  concrete register numbers every distinctness condition is a computation).

  Log side: c 1, W 2, pc 3 (also the pc register a of the fetch), s2 4, s3 5, position 6, spare 7
  (shared), output 8 (also the output register O of the replay). Program side: position 9, c 10,
  cnt 11, tm 12. Replay: R 13, tmp 14, s1 15, s2 16, S 17, fields cs m = 20 + m. ne_beq: distinct
  numbers have Nat.beq false; fresh_cs: every register below 20 avoids the fields; cs_hd: the
  fields are distinct. The structures of Pnp834, Pnp852, Pnp919, Pnp921 hold for this map
  (um_dist, um_regs, um_pr, um_pr5) and so do the Avoid conditions of Pnp924 (um_avoid).
    * cs20; ne_beq, fresh_cs, cs_hd, um_dist, um_regs, f20, avoid_cs, lt20_6, lt20_7, avoid7_cs, um_pr, um_pr5,
      um_avoid.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp924

namespace Found.Pnp927

open Found.Pnp834 (Dist)
open Found.Pnp849 (Fresh)
open Found.Pnp852 (Regs)
open Found.Pnp879 (Avoid)
open Found.Pnp919 (PR)
open Found.Pnp921 (PR5)

/-- The field registers. -/
def cs20 (m : Nat) : Nat := 20 + m

theorem ne_beq (a b : Nat) (h : a = b -> False) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem fresh_cs (r n : Nat) (h : r < 20) : Fresh cs20 r n := fun m _ =>
  ne_beq r (20 + m) (fun e => by
    rw [e] at h
    exact Nat.lt_irrefl 20 (Nat.lt_of_le_of_lt (Nat.le_add_right 20 m) h))

theorem cs_hd (n : Nat) : forall m m', m < n -> m' < n -> m' < m -> Nat.beq (cs20 m) (cs20 m') = false :=
  fun m m' _ _ hl => ne_beq (20 + m) (20 + m') (fun e =>
    Nat.lt_irrefl (20 + m') (by
      have h2 : 20 + m' < 20 + m := Nat.add_lt_add_left hl 20
      rw [e] at h2
      exact h2))

theorem um_dist : Dist 1 2 3 4 5 6 7 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
  rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem um_regs : Regs 9 10 7 3 11 12 := by
  constructor <;> rfl

theorem f20 (r : Nat) (h : Nat.ble (r + 1) 20 = true) (n : Nat) : Fresh cs20 r n :=
  fresh_cs r n (Nat.le_of_ble_eq_true h)

theorem avoid_cs (m : Nat) (l : List Nat) (h : forall r, r ∈ l -> r < 20) : Avoid (cs20 m) l := by
  induction l with
  | nil => exact True.intro
  | cons a l ih =>
    refine ⟨ne_beq (20 + m) a (fun e => ?_), ih (fun r hr => h r (List.Mem.tail a hr))⟩
    have ha : a < 20 := h a (List.Mem.head l)
    rw [← e] at ha
    exact Nat.lt_irrefl 20 (Nat.lt_of_le_of_lt (Nat.le_add_right 20 m) ha)

theorem lt20_6 (r : Nat) (h : r ∈ [9, 10, 7, 3, 11, 12]) : r < 20 := by
  cases h with
  | head => exact Nat.le_of_ble_eq_true rfl
  | tail _ h => cases h with
    | head => exact Nat.le_of_ble_eq_true rfl
    | tail _ h => cases h with
      | head => exact Nat.le_of_ble_eq_true rfl
      | tail _ h => cases h with
        | head => exact Nat.le_of_ble_eq_true rfl
        | tail _ h => cases h with
          | head => exact Nat.le_of_ble_eq_true rfl
          | tail _ h => cases h with
            | head => exact Nat.le_of_ble_eq_true rfl
            | tail _ h => cases h

theorem lt20_7 (r : Nat) (h : r ∈ [13, 14, 12, 15, 16, 17, 8]) : r < 20 := by
  cases h with
  | head => exact Nat.le_of_ble_eq_true rfl
  | tail _ h => cases h with
    | head => exact Nat.le_of_ble_eq_true rfl
    | tail _ h => cases h with
      | head => exact Nat.le_of_ble_eq_true rfl
      | tail _ h => cases h with
        | head => exact Nat.le_of_ble_eq_true rfl
        | tail _ h => cases h with
          | head => exact Nat.le_of_ble_eq_true rfl
          | tail _ h => cases h with
            | head => exact Nat.le_of_ble_eq_true rfl
            | tail _ h => cases h with
              | head => exact Nat.le_of_ble_eq_true rfl
              | tail _ h => cases h

theorem avoid7_cs (m : Nat) : Found.Pnp919.Avoid7 (cs20 m) 13 14 12 15 16 17 8 := by
  have a := avoid_cs m [13, 14, 12, 15, 16, 17, 8] lt20_7
  exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1⟩

theorem um_pr : PR 9 7 cs20 13 14 12 15 16 17 8 :=
  ⟨rfl, f20 9 rfl 4, f20 7 rfl 4, cs_hd 4,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
    fun m _ _ => avoid7_cs m⟩

theorem um_pr5 : PR5 9 7 cs20 13 14 12 15 16 17 8 :=
  ⟨rfl, f20 9 rfl 5, f20 7 rfl 5, cs_hd 5,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
    fun m _ _ => avoid7_cs m⟩

theorem um_avoid : Avoid 13 [9, 10, 7, 3, 11, 12] /\ Avoid 14 [9, 10, 7, 3, 11, 12] /\
    Avoid 17 [9, 10, 7, 3, 11, 12] /\ Avoid 8 [9, 10, 7, 3, 11, 12] /\
    (forall m, m < 5 -> Avoid (cs20 m) [9, 10, 7, 3, 11, 12]) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
    fun m _ => avoid_cs m _ lt20_6⟩

end Found.Pnp927

#print axioms Found.Pnp927.ne_beq
#print axioms Found.Pnp927.fresh_cs
#print axioms Found.Pnp927.cs_hd
#print axioms Found.Pnp927.um_dist
#print axioms Found.Pnp927.um_regs
#print axioms Found.Pnp927.f20
#print axioms Found.Pnp927.avoid_cs
#print axioms Found.Pnp927.lt20_6
#print axioms Found.Pnp927.lt20_7
#print axioms Found.Pnp927.avoid7_cs
#print axioms Found.Pnp927.um_pr
#print axioms Found.Pnp927.um_pr5
#print axioms Found.Pnp927.um_avoid
