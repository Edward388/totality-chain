/-
  T330 piece 513. found/Pnp513 -- restrictions with l stars are star sets times bit lists (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3; the count over all
  restrictions with l stars among l + d variables, cR (l + d) l, is the number of star sets
  |UM l d| times the 2^d bit lists of the fixed places).

  cR d 0 = 2^d (cr0), cR n (n + j + 1) = 0 (cr_big), |UM 0 d| = 1 (um0), |UM (l+1) 0| = |UM l 0|
  (umS0), |UM (l+1) (d+1)| = |UM l (d+1)| + |UM (l+1) d| (umSS), and by induction on l and d
      cR (l + d) l = |UM l d| * 2^d                                  (cr_um).
    * cr0, cr_big, um0, umS0, umSS, ar2, cr_um0, cr_umS, cr_um.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp512
import found.Pnp368
import found.Pnp335
import found.Pnp115
import lib.Semi

namespace Found.Pnp513

open Found.Pnp369 (cR)
open Found.Pnp471 (UM UM0 UMs)
open Found.Pnp368 (len_map len_app)

theorem cr0 : forall d : Nat, cR d 0 = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    show cR d 0 + cR d 0 = 2 ^ d * 2
    rw [cr0 d]
    exact (Found.Pnp335.dbl (2 ^ d)).symm

theorem cr_big : forall n j : Nat, cR n (n + j + 1) = 0
  | 0, _ => rfl
  | n + 1, j => by
    show cR n (n + 1 + j) + (cR n (n + 1 + j + 1) + cR n (n + 1 + j + 1)) = 0
    have e1 : n + 1 + j = n + j + 1 := by lib_nat
    have e2 : n + j + 1 + 1 = n + (j + 1) + 1 := by lib_nat
    rw [e1, cr_big n j, e2, cr_big n (j + 1)]

theorem um0 : forall d : Nat, (UM 0 d).length = 1
  | 0 => rfl
  | d + 1 => by
    show ((UM0 d).map (List.cons false)).length = 1
    rw [len_map]
    exact um0 d

theorem umS0 (l : Nat) : (UM (l + 1) 0).length = (UM l 0).length := by
  show ((UM l 0).map (List.cons true)).length = _
  exact len_map _ _

theorem umSS (l d : Nat) : (UM (l + 1) (d + 1)).length = (UM l (d + 1)).length + (UM (l + 1) d).length := by
  show ((UM l (d + 1)).map (List.cons true) ++ (UMs (UM l) d).map (List.cons false)).length = _
  rw [len_app, len_map, len_map]
  try rfl

theorem ar2 (x y p : Nat) : x * (p * 2) + (y * p + y * p) = (x + y) * (p * 2) := by lib_nat

theorem cr_um0 (d : Nat) : cR (0 + d) 0 = (UM 0 d).length * 2 ^ d := by
  rw [Nat.zero_add, cr0, um0, Found.Pnp115.one_mul']

theorem cr_umS (l : Nat) (ih : forall d, cR (l + d) l = (UM l d).length * 2 ^ d) :
    forall d, cR (l + 1 + d) (l + 1) = (UM (l + 1) d).length * 2 ^ d
  | 0 => by
    show cR l l + (cR l (l + 1) + cR l (l + 1)) = (UM (l + 1) 0).length * 1
    have hz : cR l (l + 1) = 0 := cr_big l 0
    have h : cR l l = (UM l 0).length * 1 := ih 0
    rw [hz, umS0, h]
    try rfl
  | d + 1 => by
    show cR (l + 1 + d) l + (cR (l + 1 + d) (l + 1) + cR (l + 1 + d) (l + 1)) =
      (UM (l + 1) (d + 1)).length * (2 ^ d * 2)
    have e : l + 1 + d = l + (d + 1) := by lib_nat
    rw [cr_umS l ih d, e, ih (d + 1), umSS]
    exact ar2 _ _ (2 ^ d)

theorem cr_um : forall l d : Nat, cR (l + d) l = (UM l d).length * 2 ^ d
  | 0, d => cr_um0 d
  | l + 1, d => cr_umS l (cr_um l) d

end Found.Pnp513

#print axioms Found.Pnp513.cr0
#print axioms Found.Pnp513.cr_big
#print axioms Found.Pnp513.um0
#print axioms Found.Pnp513.umS0
#print axioms Found.Pnp513.umSS
#print axioms Found.Pnp513.ar2
#print axioms Found.Pnp513.cr_um0
#print axioms Found.Pnp513.cr_umS
#print axioms Found.Pnp513.cr_um
