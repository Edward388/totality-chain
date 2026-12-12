/-
  T330 piece 514. found/Pnp514 -- each call has at most 2 cnt(M, s) 2^(D n) choices (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3: with the least loaded star
  set, the expected number of regions per restriction is at most 2 cnt(M, s)).

  With Pnp513.cr_um, cR (L n + D n) (L n) = |UM (L n) (D n)| 2^(D n), and there is at least one star
  set (um_pos), so dividing Pnp512.selA_le by the number of star sets gives
      |choices of the call| <= 2 cnt(M, s) 2^(D n)                  (selA_grp).
    * ar3, um_pos, selA_grp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp513
import found.Pnp101
import lib.Semi

namespace Found.Pnp514

open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp442 (cnt)
open Found.Pnp461 (pre)
open Found.Pnp469 (Ok)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp um_mem)
open Found.Pnp512 (selA selA_le)
open Found.Pnp513 (cr_um)

theorem ar3 (c u p : Nat) : 2 * (c * (u * p)) = (2 * c * p) * u := by lib_nat

theorem um_pos (l d : Nat) : 1 <= (UM l d).length := by
  obtain ⟨u, hu⟩ := um_mem l d
  cases e : UM l d with
  | nil => rw [e] at hu; cases hu
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Each call has at most 2 cnt(M, s) 2^(D n) choices. -/
theorem selA_grp (k : Nat) (L D : Nat -> Nat) (t : Nat) (b : Bool) (n : Nat) (f : LC) (M s : Nat)
    (hLD : L n + D n = n) (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M)
    (hlt : L n < (k + 1) * (s + 1)) (hA : 1 <= 16 * k * L n) (h2 : 2 * (16 * k * L n) <= D n) :
    (grp k (lvD (pre (t + 2) b f)) (D n) (selA k L D t b n f)).length <= 2 * cnt M s * 2 ^ (D n) := by
  have h := selA_le k L D t b n f M s hLD hO hM hlt hA h2
  have e := cr_um (L n) (D n)
  rw [hLD] at e
  rw [e, ar3] at h
  exact Found.Pnp101.cancel_r (um_pos (L n) (D n)) h

end Found.Pnp514

#print axioms Found.Pnp514.ar3
#print axioms Found.Pnp514.um_pos
#print axioms Found.Pnp514.selA_grp
