/-
  T330 piece 548. found/Pnp548 -- the least loaded star set with the region count of Pnp547 (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  If 4 * 16 k (L n) <= D n, the least loaded star set (Pnp525.selG) of a circuit with at most M
  leaf DNFs has, with E = 2^(k+1),
      |choices| * E^M <= 2 * 2^(D n) * (1 + E)^M                                  (selG_grpM),
  so a level multiplies the work by at most 2 2^(D n) (1 + 1/E)^M: the number of leaves enters
  only through the factor (1 + 2^-(k+1))^M.
    * selG_leM, b2, b3, selG_grpM.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp547
import lib.Semi

namespace Found.Pnp548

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
open Found.Pnp529 (pow_mul2)
open Found.Pnp544 (pow_addM pow_mono_base le_dest)
open Found.Pnp547 (regions_mask)

theorem selG_leM (k : Nat) (L D : Nat -> Nat) (j : Nat) (b : Bool) (n : Nat) (f : LC)
    (hLD : L n + D n = n) (hO : AllT (Ok n k) f)
    (hA : 1 <= 16 * k * L n) (h4 : 2 * (2 * (16 * k * L n)) <= D n) :
    (grp k (lvD (pre j b f)) (D n) (selG k L D j b n f)).length * (UM (L n) (D n)).length *
        2 ^ ((k + 1) * (lvD f).length) <=
      2 * cR n (L n) * (1 + 2 ^ (k + 1)) ^ (lvD f).length := by
  have hok' := pre_allT _ _ j b f hO
  have hav := (selU_mem (grp k (lvD (pre j b f)) (D n)) (L n) (D n)).2
  have r := regions_mask (lvD (pre j b f)) k (L n) (D n) k hA h4
    (fun D' hD u hu => (hok' D' hD u hu).1)
    (fun D' hD u hu y hy => by
      have h1 := (hok' D' hD u hu).2.1 y hy
      rw [<- hLD] at h1
      exact h1)
    (fun D' hD u hu => (hok' D' hD u hu).2.2)
    (tot k (lvD (pre j b f)) (L n) (D n))
    (Found.Pnp448.nodupB_of_dist _ Found.Pnp454.eqTR_eq _ (tot_dist k _ (L n) (D n)))
    (fun x hx => tot_mem k _ (L n) (D n) x hx)
  rw [lv_pre, hLD] at r
  exact Nat.le_trans (Nat.mul_le_mul_right _ hav) r

theorem b2 (U P Q : Nat) : 2 * (U * P) * Q = (2 * P * Q) * U := by lib_nat
theorem b3 (X U Y : Nat) : X * U * Y = X * Y * U := by lib_nat

/-- With E = 2^(k+1): |choices| * E^M <= 2 2^(D n) (1 + E)^M. -/
theorem selG_grpM (k : Nat) (L D : Nat -> Nat) (j : Nat) (b : Bool) (n : Nat) (f : LC) (M : Nat)
    (hLD : L n + D n = n) (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M)
    (hA : 1 <= 16 * k * L n) (h4 : 2 * (2 * (16 * k * L n)) <= D n) :
    (grp k (lvD (pre j b f)) (D n) (selG k L D j b n f)).length * (2 ^ (k + 1)) ^ M <=
      2 * 2 ^ (D n) * (1 + 2 ^ (k + 1)) ^ M := by
  have h := selG_leM k L D j b n f hLD hO hA h4
  have e := cr_um (L n) (D n)
  rw [hLD] at e
  rw [e, b2 (UM (L n) (D n)).length (2 ^ (D n)) _, b3 _ (UM (L n) (D n)).length (2 ^ ((k + 1) * (lvD f).length)),
    Nat.mul_comm (k + 1) (lvD f).length, <- pow_mul2 (k + 1) (lvD f).length] at h
  have h1 := Found.Pnp101.cancel_r (um_pos (L n) (D n)) h
  obtain ⟨i, ei⟩ := le_dest hM
  rw [<- ei, pow_addM (2 ^ (k + 1)) (lvD f).length i, pow_addM (1 + 2 ^ (k + 1)) (lvD f).length i]
  have h2 := Nat.mul_le_mul h1 (pow_mono_base (2 ^ (k + 1)) (1 + 2 ^ (k + 1)) (Nat.le_add_left _ 1) i)
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h2 (Nat.le_of_eq ?_))
  · exact (Found.Owf10.mul_assoc' _ _ _).symm
  · exact Found.Owf10.mul_assoc' _ _ _

end Found.Pnp548

#print axioms Found.Pnp548.selG_leM
#print axioms Found.Pnp548.b2
#print axioms Found.Pnp548.b3
#print axioms Found.Pnp548.selG_grpM
