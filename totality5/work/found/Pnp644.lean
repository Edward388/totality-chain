/-
  T330 piece 644. found/Pnp644 -- the height of the query trees (route W, algorithmic side: the
  bound H of Pnp642.Bnd from the width and the number of terms).

  The full tree on a list of variables has the length of the list as height (ht_full), fsts keeps
  the length (len_fsts), and the longest path of a tree has its height (Pnp571.lpath_len). With
  the height of the canonical tree (Pnp340.ct_ht, at most w s for a DNF of width w with s terms),
  every query tree full (fsts (lpath (ct E rho))) of such a DNF has height at most w s
  (hok_of_wd).
    * mx_self, ht_full, len_fsts, hok_of_wd.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp642
import found.Pnp554
import found.Pnp340

namespace Found.Pnp644

open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp364 (fsts)
open Found.Pnp422 (ht mx)
open Found.Pnp571 (lpath lpath_len)
open Found.Pnp572 (full)
open Found.Pnp642 (HOk)

theorem mx_self : forall a : Nat, mx a a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (mx_self a)

theorem ht_full : forall vs : List Nat, ht (full vs) = vs.length
  | [] => rfl
  | v :: vs => by
    show mx (ht (full vs)) (ht (full vs)) + 1 = vs.length + 1
    rw [mx_self, ht_full vs]

theorem len_fsts : forall p : List (Nat × Bool), (fsts p).length = p.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ (len_fsts p)

/-- The query trees of a DNF of width w with at most s terms have height at most w s. -/
theorem hok_of_wd (w s : Nat) (E : DNF) (hw : Found.Pnp340.Wd w E) (hs : E.length <= s) : HOk (w * s) E := by
  intro rho
  rw [ht_full, len_fsts, lpath_len, ← Found.Pnp554.ht_eq]
  exact Nat.le_trans (Found.Pnp340.ct_ht w E hw rho) (Nat.mul_le_mul_left w hs)

end Found.Pnp644

#print axioms Found.Pnp644.mx_self
#print axioms Found.Pnp644.ht_full
#print axioms Found.Pnp644.len_fsts
#print axioms Found.Pnp644.hok_of_wd
