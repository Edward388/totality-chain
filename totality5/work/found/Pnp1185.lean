/-
  T330 piece 1185. found/Pnp1185 -- a register layout for the nested loops (route (a)-2, PNP_MAP
  note 91 progress 14, step (s4b): with u k = b + 2 k and v k = b + 2 k + 1 above the budget
  register L < b, the registers of all levels are distinct, so Dist of Pnp1181 holds for every
  depth m).

  ul, vl, lt_u, lt_v, dist_layout.
    * ul, vl; lt_u, lt_v, dist_layout.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1181
import found.Owf72

namespace Found.Pnp1185

open Found.Pnp1181 (Dist)
open Found.Owf72 (beq_lt beq_gt)

def ul (b : Nat) (k : Nat) : Nat := b + 2 * k
def vl (b : Nat) (k : Nat) : Nat := b + 2 * k + 1

theorem lt_v (b j k : Nat) (h : j <= k) : b + 2 * j + 1 < b + 2 * (k + 1) :=
  Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) b))

theorem lt_u (b j k : Nat) (h : j <= k) : b + 2 * j < b + 2 * (k + 1) :=
  Nat.lt_trans (Nat.lt_succ_self _) (lt_v b j k h)

theorem le_u (b k : Nat) : b <= b + 2 * k := Nat.le_add_right b _

theorem dist_layout (b L : Nat) (hL : L < b) : forall m, Dist (ul b) (vl b) L m
  | 0 => ⟨beq_lt _ _ (Nat.lt_succ_self _), beq_gt _ _ (Nat.lt_of_lt_of_le hL (le_u b 0)),
      beq_gt _ _ (Nat.lt_of_lt_of_le hL (Nat.le_succ_of_le (le_u b 0)))⟩
  | m + 1 => ⟨⟨beq_lt _ _ (Nat.lt_succ_self _), beq_gt _ _ (Nat.lt_of_lt_of_le hL (le_u b (m + 1))),
      beq_gt _ _ (Nat.lt_of_lt_of_le hL (Nat.le_succ_of_le (le_u b (m + 1)))),
      fun j hj => ⟨beq_lt _ _ (lt_u b j m hj), beq_lt _ _ (Nat.lt_trans (lt_u b j m hj) (Nat.lt_succ_self _)),
        beq_lt _ _ (lt_v b j m hj), beq_lt _ _ (Nat.lt_trans (lt_v b j m hj) (Nat.lt_succ_self _))⟩⟩,
      dist_layout b L hL m⟩

end Found.Pnp1185

#print axioms Found.Pnp1185.lt_v
#print axioms Found.Pnp1185.lt_u
#print axioms Found.Pnp1185.le_u
#print axioms Found.Pnp1185.dist_layout
