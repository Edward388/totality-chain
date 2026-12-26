/-
  T330 piece 2950. found/Pnp2950 -- cell 3, step C3-7 (s2d-2): computations on the input padded by a field.
  padF u w = 1^(2^|u|) 0 w. The stage padK of Pnp2949 first, then any stages Fs: on enc u w they run Fs on padF u w
  (frun_padK). So if h is computed (CompF P h, fuel pe cf |v|) and P holds on padded strings, then one stage list
  computes h (padF u w) from enc u w with fuel 13 * 2^|u| + 8 |u| + 6 |w| + 8 + pe cf |padF u w| (padK_comp), as in
  Pnp278 but with the padding sized by the field u only.
    * padF, padF_len, frun_padK, padK_comp.
  CIC dependence: none.
-/
import found.Pnp2949
import found.Pnp278
namespace Found.Pnp2950
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp4 (enc)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf125 (frun frun_mono_add)
open Found.Owf219 (CompF)
open Found.Pnp2949 (padK padK_res)

def padF (u w : List Bool) : List Bool := tr (pow2 u.length) ++ false :: w

theorem padF_len (u w : List Bool) : (padF u w).length = pow2 u.length + (w.length + 1) :=
  Found.Pnp278.tr_app_len (false :: w) (pow2 u.length)

/-- The field padding stage first, then any stages. -/
theorem frun_padK (Fs : List (List Ins)) (u w : List Bool) (t : Nat)
    (ht : 13 * pow2 u.length + 8 * u.length + 6 * w.length + 8 <= t) :
    frun ([padK] ++ Fs) t (enc u w) = frun Fs t (padF u w) := by
  have h1 : frun [padK] t (enc u w) = some (padF u w) := by
    show Found.Owf124.pick (Found.Owf4.resRM padK t (enc u w)) (frun [] t) none = some (padF u w)
    rw [padK_res u w t ht]
    rfl
  exact Found.Owf287.frun_app_some Fs t [padK] (enc u w) (padF u w) h1

/-- **A computed map on the field-padded input.** -/
theorem padK_comp (P : List Bool -> Prop) (h : List Bool -> List Bool) (c : CompF P h) :
    Exists fun Fs : List (List Ins) => Exists fun cf : PE => forall u w, P (padF u w) -> forall t,
      (13 * pow2 u.length + 8 * u.length + 6 * w.length + 8) + pe cf (padF u w).length <= t ->
      frun Fs t (enc u w) = some (h (padF u w)) :=
  match c with
  | Exists.intro Fs (Exists.intro cf hF) => by
    refine Exists.intro ([padK] ++ Fs) (Exists.intro cf (fun u w hz t ht => ?_))
    have ⟨m, hm, ha⟩ := Found.Pnp278.le_sub_add _ _ t ht
    rw [frun_padK Fs u w t ha, hm]
    exact frun_mono_add Fs _ (padF u w) _ (hF (padF u w) (h (padF u w)) (And.intro hz rfl)) m

end Found.Pnp2950

#print axioms Found.Pnp2950.padF_len
#print axioms Found.Pnp2950.frun_padK
#print axioms Found.Pnp2950.padK_comp
