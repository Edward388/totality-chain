/-
  T330 piece 532. found/Pnp532 -- with enough fixed variables each call has at most 2 2^(D n)
  choices (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3; the least
  loaded star set of Pnp525.selG with the count of Pnp531 in place of Pnp470).

  If the circuit has at most M leaf DNFs and 2 * 16 (M+1) k (L n) <= D n, the regions of all star
  sets number at most 2 cR n (L n) (Pnp531.regions_totalP), so the least loaded star set has
      |choices| <= 2 * 2^(D n)                                                    (selG_grpP),
  independent of M (Pnp513.cr_um, Pnp514.um_pos).
    * fac_mono, a6, selG_leP, a5, selG_grpP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp531

namespace Found.Pnp532

open Found.Pnp369 (cR)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp461 (pre)
open Found.Pnp469 (Ok pre_allT lv_pre)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp tot tot_mem tot_dist)
open Found.Pnp474 (selU_mem)
open Found.Pnp513 (cr_um)
open Found.Pnp514 (um_pos)
open Found.Pnp525 (selG)
open Found.Pnp531 (regions_totalP)

theorem fac_mono (a b w l : Nat) (h : a <= b) : 16 * (a + 1) * w * l <= 16 * (b + 1) * w * l :=
  Nat.mul_le_mul_right l (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 16 (Nat.succ_le_succ h)))

theorem a6 (k l : Nat) : 16 * k * l = 16 * (0 + 1) * k * l := by lib_nat

theorem selG_leP (k : Nat) (L D : Nat -> Nat) (j : Nat) (b : Bool) (n : Nat) (f : LC) (M : Nat)
    (hLD : L n + D n = n) (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M)
    (hA : 1 <= 16 * k * L n) (h2 : 2 * (16 * (M + 1) * k * L n) <= D n) :
    (grp k (lvD (pre j b f)) (D n) (selG k L D j b n f)).length * (UM (L n) (D n)).length <=
      2 * cR n (L n) := by
  have hok' := pre_allT _ _ j b f hO
  have hav := (selU_mem (grp k (lvD (pre j b f)) (D n)) (L n) (D n)).2
  have hlen : (lvD (pre j b f)).length <= M := by rw [lv_pre]; exact hM
  have hA' : 1 <= 16 * ((lvD (pre j b f)).length + 1) * k * L n := by
    exact Nat.le_trans hA (Nat.le_trans (Nat.le_of_eq (a6 k (L n))) (fac_mono 0 _ k (L n) (Nat.zero_le _)))
  have h2' : 2 * (16 * ((lvD (pre j b f)).length + 1) * k * L n) <= D n :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (fac_mono _ M k (L n) hlen)) h2
  have r := regions_totalP (lvD (pre j b f)) k (L n) (D n) k hA' h2'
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
  rw [hLD]
  exact Nat.le_refl _

theorem a5 (U P : Nat) : 2 * (U * P) = (2 * P) * U := by lib_nat

/-- The least loaded star set has at most 2 * 2^(D n) choices. -/
theorem selG_grpP (k : Nat) (L D : Nat -> Nat) (j : Nat) (b : Bool) (n : Nat) (f : LC) (M : Nat)
    (hLD : L n + D n = n) (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M)
    (hA : 1 <= 16 * k * L n) (h2 : 2 * (16 * (M + 1) * k * L n) <= D n) :
    (grp k (lvD (pre j b f)) (D n) (selG k L D j b n f)).length <= 2 * 2 ^ (D n) := by
  have h := selG_leP k L D j b n f M hLD hO hM hA h2
  have e := cr_um (L n) (D n)
  rw [hLD] at e
  rw [e, a5] at h
  exact Found.Pnp101.cancel_r (um_pos (L n) (D n)) h

end Found.Pnp532

#print axioms Found.Pnp532.fac_mono
#print axioms Found.Pnp532.a6
#print axioms Found.Pnp532.selG_leP
#print axioms Found.Pnp532.a5
#print axioms Found.Pnp532.selG_grpP
