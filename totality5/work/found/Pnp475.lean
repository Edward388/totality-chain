/-
  T330 piece 475. found/Pnp475 -- the number of restrictions splits by star set (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3 with a fixed star set).

  The restrictions with l stars among l + d places number |UM l d| * 2^d (cr_um): one star set and
  one value for each fixed place. Together with Pnp474 the bound per level becomes
  2 cnt(M, s n) 2^(d n) regions for the least loaded star set.
    * len_map', cr_zero, cr_um.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp471
import found.Pnp439
import found.Pnp464
import lib.Semi
import found.Pnp369

namespace Found.Pnp475

open Found.Pnp369 (cR)
open Found.Pnp439 (p2)
open Found.Pnp464 (len_app)
open Found.Pnp471 (UM)

theorem len_map' {α β : Type} (f : α -> β) : forall l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' f l)

/-- No restriction has more stars than places. -/
theorem cr_zero : forall (n j : Nat), cR n (n + j + 1) = 0
  | 0, _ => rfl
  | n + 1, j => by
    show cR n (n + 1 + j) + (cR n (n + 1 + j + 1) + cR n (n + 1 + j + 1)) = 0
    have e1 : n + 1 + j = n + j + 1 := Nat.add_right_comm n 1 j
    have z1 : cR n (n + j + 1) = 0 := cr_zero n j
    have z2 : cR n (n + j + 1 + 1) = 0 := cr_zero n (j + 1)
    rw [e1, z2, z1]

theorem alg (A B P : Nat) : A * (P + P) + (B * P + B * P) = (A + B) * (P + P) := by lib_nat

theorem alg1 (A P : Nat) : A * P + A * P = A * (P + P) := by lib_nat

/-- Restrictions with l stars among l + d places: a star set and a value for each fixed place. -/
theorem cr_um : forall (n l d : Nat), l + d = n -> cR n l = (UM l d).length * p2 d
  | 0, 0, 0, _ => rfl
  | 0, l + 1, 0, h => by cases h
  | 0, _, d + 1, h => by cases h
  | n + 1, 0, 0, h => by cases h
  | n + 1, l + 1, 0, h => by
    have hl : l = n := Nat.succ.inj h
    have ih : cR n l = (UM l 0).length * p2 0 := cr_um n l 0 hl
    show cR n l + (cR n (l + 1) + cR n (l + 1)) = ((UM l 0).map (List.cons true)).length * 1
    have z : cR n (l + 1) = 0 := by rw [← hl]; exact cr_zero l 0
    rw [z, len_map', ih]
    try rfl
  | n + 1, 0, d + 1, h => by
    have ih : cR n 0 = (UM 0 d).length * p2 d := cr_um n 0 d (Nat.succ.inj h)
    show cR n 0 + cR n 0 = ((UM 0 d).map (List.cons false)).length * (p2 d + p2 d)
    rw [len_map', ih, alg1]
  | n + 1, l + 1, d + 1, h => by
    have h1 : l + 1 + d = n := Nat.succ.inj h
    have h2 : l + (d + 1) = n := by
      rw [← h1]; exact (Nat.add_right_comm l 1 d).symm
    show cR n l + (cR n (l + 1) + cR n (l + 1)) =
      ((UM l (d + 1)).map (List.cons true) ++ (UM (l + 1) d).map (List.cons false)).length * (p2 d + p2 d)
    rw [len_app, len_map', len_map', cr_um n l (d + 1) h2, cr_um n (l + 1) d h1]
    show (UM l (d + 1)).length * (p2 d + p2 d) + ((UM (l + 1) d).length * p2 d + (UM (l + 1) d).length * p2 d) =
      ((UM l (d + 1)).length + (UM (l + 1) d).length) * (p2 d + p2 d)
    exact alg _ _ _

end Found.Pnp475

#print axioms Found.Pnp475.len_map'
#print axioms Found.Pnp475.cr_zero
#print axioms Found.Pnp475.alg
#print axioms Found.Pnp475.alg1
#print axioms Found.Pnp475.cr_um
