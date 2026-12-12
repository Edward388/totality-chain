/-
  T330 piece 512. found/Pnp512 -- the least loaded star set bounds the choices of every call (route
  W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3 with the random star set
  replaced by the least loaded one, Pnp473 amin).

  selA picks, for the call at depth t + 2 on f with n = L n + D n variables, the star set of
  UM (L n) (D n) with the fewest choices (Pnp474 selU of Pnp473 amin). It is a star set of the
  right shape (selA_mem), so Pnp511.cntS with this selector counts correctly. If the leaf terms of f
  are consistent, of width at most k and on the n variables, f has at most M leaves, and
  L n < (k+1)(s+1), 1 <= 16 k L n, 2 (16 k L n) <= D n, then the choices of the call, times the
  number of star sets, are at most 2 cnt(M, s) cR(n, L n) (selA_le; by Pnp470 regions_totalL).
    * selA, selA_mem, selA_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp511
import found.Pnp474

namespace Found.Pnp512

open Found.Pnp369 (cR)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp442 (cnt)
open Found.Pnp461 (pre)
open Found.Pnp468 (cnt_mono)
open Found.Pnp469 (Ok pre_allT lv_pre)
open Found.Pnp470 (regions_totalL)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp tot tot_mem tot_dist)
open Found.Pnp473 (amin)
open Found.Pnp474 (selU selU_mem)

/-- The least loaded star set of the call at depth t + 2 on f with n variables. -/
def selA (k : Nat) (L D : Nat -> Nat) (t : Nat) (b : Bool) (n : Nat) (f : LC) : List Bool :=
  selU (amin (grp k (lvD (pre (t + 2) b f)) (D n)) (UM (L n) (D n)))

theorem selA_mem (k : Nat) (L D : Nat -> Nat) (t : Nat) (b : Bool) (n : Nat) (f : LC) :
    selA k L D t b n f ∈ UM (L n) (D n) :=
  (selU_mem (grp k (lvD (pre (t + 2) b f)) (D n)) (L n) (D n)).1

/-- The choices of the call times the number of star sets are few. -/
theorem selA_le (k : Nat) (L D : Nat -> Nat) (t : Nat) (b : Bool) (n : Nat) (f : LC) (M s : Nat)
    (hLD : L n + D n = n) (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M)
    (hlt : L n < (k + 1) * (s + 1)) (hA : 1 <= 16 * k * L n) (h2 : 2 * (16 * k * L n) <= D n) :
    (grp k (lvD (pre (t + 2) b f)) (D n) (selA k L D t b n f)).length * (UM (L n) (D n)).length <=
      2 * (cnt M s * cR n (L n)) := by
  have hok' := pre_allT _ _ (t + 2) b f hO
  have hav := (selU_mem (grp k (lvD (pre (t + 2) b f)) (D n)) (L n) (D n)).2
  have r := regions_totalL (lvD (pre (t + 2) b f)) k (L n) (D n) k s hlt hA h2
    (fun D' hD u hu => (hok' D' hD u hu).1)
    (fun D' hD u hu y hy => by
      have h1 := (hok' D' hD u hu).2.1 y hy
      rw [← hLD] at h1
      exact h1)
    (fun D' hD u hu => (hok' D' hD u hu).2.2)
    (tot k (lvD (pre (t + 2) b f)) (L n) (D n))
    (Found.Pnp448.nodupB_of_dist _ Found.Pnp454.eqTR_eq _ (tot_dist k _ (L n) (D n)))
    (fun x hx => tot_mem k _ (L n) (D n) x hx)
  refine Nat.le_trans (Nat.le_trans hav r) ?_
  rw [hLD, lv_pre]
  obtain ⟨j, hj⟩ := Nat.le.dest hM
  have hc : cnt (lvD f).length s <= cnt M s := by
    rw [← hj]; exact cnt_mono s _ j
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hc)

end Found.Pnp512

#print axioms Found.Pnp512.selA_mem
#print axioms Found.Pnp512.selA_le
