/-
  T330 piece 525. found/Pnp525 -- the least loaded star set at any depth (route W, algorithmic
  side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3; the same averaging as Pnp512 and Pnp514
  for the leaf DNFs of pre j b f with any j, in particular j = 1 at the last level).

  selG k L D j b n f is the least loaded star set for the leaf DNFs of pre j b f (Pnp473.amin,
  Pnp474.selU); it lies in UM (L n) (D n) (selG_mem) and its choices are few:
      |grp ... (selG ...)| <= 2 cnt(M, s) 2^(D n)                               (selG_grp),
  by Pnp470.regions_totalL, Pnp513.cr_um and Pnp514.um_pos.
    * selG, selG_mem, selG_le, selG_grp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp524

namespace Found.Pnp525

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
open Found.Pnp513 (cr_um)
open Found.Pnp514 (ar3 um_pos)

/-- The least loaded star set for the leaf DNFs of pre j b f. -/
def selG (k : Nat) (L D : Nat -> Nat) (j : Nat) (b : Bool) (n : Nat) (f : LC) : List Bool :=
  selU (amin (grp k (lvD (pre j b f)) (D n)) (UM (L n) (D n)))

theorem selG_mem (k : Nat) (L D : Nat -> Nat) (j : Nat) (b : Bool) (n : Nat) (f : LC) :
    selG k L D j b n f ∈ UM (L n) (D n) :=
  (selU_mem (grp k (lvD (pre j b f)) (D n)) (L n) (D n)).1

theorem selG_le (k : Nat) (L D : Nat -> Nat) (j : Nat) (b : Bool) (n : Nat) (f : LC) (M s : Nat)
    (hLD : L n + D n = n) (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M)
    (hlt : L n < (k + 1) * (s + 1)) (hA : 1 <= 16 * k * L n) (h2 : 2 * (16 * k * L n) <= D n) :
    (grp k (lvD (pre j b f)) (D n) (selG k L D j b n f)).length * (UM (L n) (D n)).length <=
      2 * (cnt M s * cR n (L n)) := by
  have hok' := pre_allT _ _ j b f hO
  have hav := (selU_mem (grp k (lvD (pre j b f)) (D n)) (L n) (D n)).2
  have r := regions_totalL (lvD (pre j b f)) k (L n) (D n) k s hlt hA h2
    (fun D' hD u hu => (hok' D' hD u hu).1)
    (fun D' hD u hu y hy => by
      have h1 := (hok' D' hD u hu).2.1 y hy
      rw [← hLD] at h1
      exact h1)
    (fun D' hD u hu => (hok' D' hD u hu).2.2)
    (tot k (lvD (pre j b f)) (L n) (D n))
    (Found.Pnp448.nodupB_of_dist _ Found.Pnp454.eqTR_eq _ (tot_dist k _ (L n) (D n)))
    (fun x hx => tot_mem k _ (L n) (D n) x hx)
  refine Nat.le_trans (Nat.le_trans hav r) ?_
  rw [hLD, lv_pre]
  obtain ⟨i, hi⟩ := Nat.le.dest hM
  have hc : cnt (lvD f).length s <= cnt M s := by
    rw [← hi]; exact cnt_mono s _ i
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hc)

/-- The least loaded star set has at most 2 cnt(M, s) 2^(D n) choices. -/
theorem selG_grp (k : Nat) (L D : Nat -> Nat) (j : Nat) (b : Bool) (n : Nat) (f : LC) (M s : Nat)
    (hLD : L n + D n = n) (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M)
    (hlt : L n < (k + 1) * (s + 1)) (hA : 1 <= 16 * k * L n) (h2 : 2 * (16 * k * L n) <= D n) :
    (grp k (lvD (pre j b f)) (D n) (selG k L D j b n f)).length <= 2 * cnt M s * 2 ^ (D n) := by
  have h := selG_le k L D j b n f M s hLD hO hM hlt hA h2
  have e := cr_um (L n) (D n)
  rw [hLD] at e
  rw [e, ar3] at h
  exact Found.Pnp101.cancel_r (um_pos (L n) (D n)) h

end Found.Pnp525

#print axioms Found.Pnp525.selG_mem
#print axioms Found.Pnp525.selG_le
#print axioms Found.Pnp525.selG_grp
