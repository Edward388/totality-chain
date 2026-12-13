/-
  T330 piece 1356. found/Pnp1356 -- what the claim check of Pnp1354 says about numbers (route (a)-2,
  step (viii), PNP_MAP note 91 progress 50): node numbers are binary fields read by binV (least
  significant bit first), and node 0, the all-zero field, stands for "no earlier toucher". allF_val
  and val_allF: a field is all zeros exactly when its value is 0. clm_sound: a passing claim check
  either has a set flag and a node number equal to the named source field, or a clear flag with
  entry value 0 and source value 0. clm_comp: the honest entries pass (a set flag followed by the
  source field itself, or a clear flag with zero entry and zero source).

  allF_val, val_allF, clm_sound, clm_comp.
    * allF_val, val_allF, clm_sound, clm_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1354

namespace Found.Pnp1356

open Found.Pnp774 (binV)
open Found.Pnp1353 (eqB eqB_sound eqB_refl)
open Found.Pnp1354 (allF clmB)

/-- An all-zero field has value 0. -/
theorem allF_val : forall l : List Bool, allF l = true -> binV l = 0
  | [], _ => rfl
  | false :: l, h => by
    show 2 * binV l = 0
    rw [allF_val l h]
  | true :: _, h => nomatch h

theorem dbl_zero (n : Nat) (h : 2 * n = 0) : n = 0 :=
  match n, h with
  | 0, _ => rfl
  | _ + 1, h => Nat.noConfusion h

/-- A field of value 0 is all zeros. -/
theorem val_allF : forall l : List Bool, binV l = 0 -> allF l = true
  | [], _ => rfl
  | false :: l, h => val_allF l (dbl_zero (binV l) h)
  | true :: _, h => Nat.noConfusion h

/-- A passing claim check, in numbers. -/
theorem clm_sound (c w : List Bool) (h : clmB c w = true) :
    c = true :: w \/ (Exists fun u => c = false :: u /\ binV u = 0 /\ binV w = 0) := by
  cases c with
  | nil => exact nomatch h
  | cons b u =>
    cases b with
    | true => exact Or.inl (congrArg (List.cons true) (eqB_sound u w h))
    | false =>
      have h' : (allF u && allF w) = true := h
      cases hu : allF u with
      | false => rw [hu] at h'; exact nomatch h'
      | true =>
        rw [hu] at h'
        exact Or.inr ⟨u, rfl, allF_val u hu, allF_val w h'⟩

/-- The honest claim entries pass. -/
theorem clm_comp (w : List Bool) : clmB (true :: w) w = true := eqB_refl w

theorem clm_comp0 (u w : List Bool) (hu : binV u = 0) (hw : binV w = 0) : clmB (false :: u) w = true := by
  show (allF u && allF w) = true
  rw [val_allF u hu, val_allF w hw]; rfl

end Found.Pnp1356

#print axioms Found.Pnp1356.allF_val
#print axioms Found.Pnp1356.dbl_zero
#print axioms Found.Pnp1356.val_allF
#print axioms Found.Pnp1356.clm_sound
#print axioms Found.Pnp1356.clm_comp
#print axioms Found.Pnp1356.clm_comp0
