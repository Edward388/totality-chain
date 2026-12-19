/-
  T330 piece 1849. found/Pnp1849 -- the fields of one honest cone item (route (a)-2, PNP_MAP note 91
  progress 506, completeness step H9d1e25-7n): the item of the honest witness for node u + 1 is the run
  of fields itemF: its node code bitsW W (u + 1), its pc code bitsW W pc, its record list recs, and its
  readouts ro r 0, ro r 1 for the registers r < T in order (roL). Field 0 is the node code, field 1 the
  pc code, field 2 + j record j, and field 2 + |recs| + 2 r + e the readout ro r e (itemF_node,
  itemF_pc, itemF_rec, itemF_ro); every field has width W when the records and readouts do
  (itemF_allW), and the item has 2 + |recs| + 2 T fields (itemF_len).

  roL, itemF; nthL_app1, nthL_app2, len_app', allW_app, len_roL, roL_nth, allW_roL, itemF_node,
  itemF_pc, itemF_rec, itemF_ro, itemF_len, itemF_allW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1653
import found.Pnp1385

namespace Found.Pnp1849

set_option autoImplicit false

open Found.Pnp1653 (AllW nthL)
open Found.Pnp1385 (bitsW len_bitsW)

/-- The readouts ro r 0, ro r 1 of the registers r < T in order. -/
def roL (ro : Nat -> Nat -> List Bool) : Nat -> List (List Bool)
  | 0 => []
  | T + 1 => roL ro T ++ [ro T 0, ro T 1]

/-- The fields of one item. -/
def itemF (W u pc : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool) (T : Nat) : List (List Bool) :=
  bitsW W (u + 1) :: bitsW W pc :: (recs ++ roL ro T)

theorem len_app' : forall (A B : List (List Bool)), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = (A.length + 1) + B.length
    rw [len_app' A B, Nat.add_right_comm]

theorem nthL_app1 : forall (A B : List (List Bool)) (t : Nat), t < A.length -> nthL (A ++ B) t = nthL A t
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, t + 1, h => nthL_app1 A B t (Nat.lt_of_succ_lt_succ h)

theorem nthL_app2 : forall (A B : List (List Bool)) (t : Nat), nthL (A ++ B) (A.length + t) = nthL B t
  | [], B, t => by show nthL B (0 + t) = nthL B t; rw [Nat.zero_add]
  | a :: A, B, t => by
    have e : (a :: A).length + t = (A.length + t) + 1 := Nat.add_right_comm A.length 1 t
    rw [e]
    exact nthL_app2 A B t

theorem allW_app (W : Nat) : forall (A B : List (List Bool)), AllW W A -> AllW W B -> AllW W (A ++ B)
  | [], _, _, hB => hB
  | _ :: A, B, hA, hB => ⟨hA.1, allW_app W A B hA.2 hB⟩

theorem len_roL (ro : Nat -> Nat -> List Bool) : forall T, (roL ro T).length = 2 * T
  | 0 => rfl
  | T + 1 => by
    show (roL ro T ++ [ro T 0, ro T 1]).length = 2 * T + 2
    rw [len_app', len_roL ro T]
    rfl

theorem lt_two : forall e, e < 2 -> e = 0 \/ e = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | _ + 2, h => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero _)

theorem roL_nth (ro : Nat -> Nat -> List Bool) : forall T r e, r < T -> e < 2 -> nthL (roL ro T) (2 * r + e) = ro r e
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | T + 1, r, e, hr, he => by
    show nthL (roL ro T ++ [ro T 0, ro T 1]) (2 * r + e) = ro r e
    cases Nat.lt_or_ge r T with
    | inl hlt =>
      have hi : 2 * r + e < (roL ro T).length := by
        rw [len_roL ro T]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left he (2 * r))
          (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hlt))
      rw [nthL_app1 _ _ _ hi]
      exact roL_nth ro T r e hlt he
    | inr hge =>
      have hrT : r = T := Nat.le_antisymm (Nat.le_of_lt_succ hr) hge
      rw [hrT]
      have e2 : 2 * T + e = (roL ro T).length + e := by rw [len_roL ro T]
      rw [e2, nthL_app2]
      cases lt_two e he with
      | inl h0 => rw [h0]; rfl
      | inr h1 => rw [h1]; rfl

theorem allW_roL (W : Nat) (ro : Nat -> Nat -> List Bool)
    (hw : forall r e, (ro r e).length = W) : forall T, AllW W (roL ro T)
  | 0 => trivial
  | T + 1 => allW_app W _ _ (allW_roL W ro hw T) ⟨hw T 0, hw T 1, trivial⟩

theorem itemF_node (W u pc : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool) (T : Nat) :
    nthL (itemF W u pc recs ro T) 0 = bitsW W (u + 1) := rfl

theorem itemF_pc (W u pc : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool) (T : Nat) :
    nthL (itemF W u pc recs ro T) 1 = bitsW W pc := rfl

theorem itemF_rec (W u pc : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool) (T j : Nat)
    (hj : j < recs.length) : nthL (itemF W u pc recs ro T) (2 + j) = nthL recs j := by
  rw [Nat.add_comm 2 j]
  show nthL (bitsW W (u + 1) :: bitsW W pc :: (recs ++ roL ro T)) (j + 2) = nthL recs j
  exact nthL_app1 recs (roL ro T) j hj

theorem itemF_ro (W u pc : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool) (T r e : Nat)
    (hr : r < T) (he : e < 2) :
    nthL (itemF W u pc recs ro T) (2 + recs.length + 2 * r + e) = ro r e := by
  have e1 : 2 + recs.length + 2 * r + e = (recs.length + (2 * r + e)) + 2 := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 2 _]
  rw [e1]
  show nthL (recs ++ roL ro T) (recs.length + (2 * r + e)) = ro r e
  rw [nthL_app2]
  exact roL_nth ro T r e hr he

theorem itemF_len (W u pc : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool) (T : Nat) :
    (itemF W u pc recs ro T).length = 2 + recs.length + 2 * T := by
  show (recs ++ roL ro T).length + 1 + 1 = _
  rw [len_app', len_roL ro T, Nat.add_assoc, Nat.add_comm _ 2, Nat.add_assoc]

theorem itemF_allW (W u pc : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool) (T : Nat)
    (hrec : AllW W recs) (hro : forall r e, (ro r e).length = W) : AllW W (itemF W u pc recs ro T) :=
  ⟨len_bitsW W (u + 1), len_bitsW W pc, allW_app W _ _ hrec (allW_roL W ro hro T)⟩

end Found.Pnp1849

#print axioms Found.Pnp1849.len_app'
#print axioms Found.Pnp1849.nthL_app1
#print axioms Found.Pnp1849.nthL_app2
#print axioms Found.Pnp1849.allW_app
#print axioms Found.Pnp1849.len_roL
#print axioms Found.Pnp1849.lt_two
#print axioms Found.Pnp1849.roL_nth
#print axioms Found.Pnp1849.allW_roL
#print axioms Found.Pnp1849.itemF_node
#print axioms Found.Pnp1849.itemF_pc
#print axioms Found.Pnp1849.itemF_rec
#print axioms Found.Pnp1849.itemF_ro
#print axioms Found.Pnp1849.itemF_len
#print axioms Found.Pnp1849.itemF_allW
