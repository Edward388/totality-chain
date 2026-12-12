/-
  T330 piece 278. found/Pnp278 -- computations on the padded input: the staged program
  padP :: Fs computes h (1^(2^|z|) 0 z) from z with fuel exponential in |z| (route W, step W4a).

  padE z = 1^(2^|z|) 0 z. If h is computed (CompF P h, fuel pe cf |w|) and P holds on padded
  strings, then frun (padP :: Fs) t z = some (h (padE z)) for every fuel t from
  13 * 2^|z| + 11 |z| + 6 + pe cf |padE z| on (frun_app_some, Pnp277.pad_res, frun_mono_add).
  This is the deterministic exponential-time computation of the chain: the fuel is polynomial in
  the padded length, i.e. exponential in |z|.
    * padE, padE_len, frun_pad, pad_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp277

namespace Found.Pnp278

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf125 (frun frun_mono_add)
open Found.Owf219 (CompF)
open Found.Owf147 (tr_len)
open Found.Pnp277 (padP pad_res)

def padE (z : List Bool) : List Bool := tr (pow2 z.length) ++ false :: z

theorem tr_app_len (l : List Bool) : forall n : Nat, (tr n ++ l).length = n + l.length
  | 0 => (Nat.zero_add _).symm
  | n + 1 => (congrArg Nat.succ (tr_app_len l n)).trans (Nat.succ_add n l.length).symm

theorem padE_len (z : List Bool) : (padE z).length = pow2 z.length + (z.length + 1) :=
  tr_app_len (false :: z) (pow2 z.length)

/-- The padding stage first, then any stages. -/
theorem frun_pad (Fs : List (List Ins)) (z : List Bool) (t : Nat) (ht : 13 * pow2 z.length + 11 * z.length + 6 <= t) :
    frun ([padP] ++ Fs) t z = frun Fs t (padE z) := by
  have h1 : frun [padP] t z = some (padE z) := by
    show Found.Owf124.pick (Found.Owf4.resRM padP t z) (frun [] t) none = some (padE z)
    rw [pad_res z t ht]
    rfl
  exact Found.Owf287.frun_app_some Fs t [padP] z (padE z) h1

theorem le_sub_add (a b t : Nat) (h : a + b <= t) : Exists fun m => t = b + m /\ a <= t := by
  have ⟨k, hk⟩ := Found.Pnp265.le_ex (a + b) t h
  refine Exists.intro (a + k) (And.intro ?_ (Nat.le_trans (Nat.le_add_right a b) h))
  rw [<- hk]
  lib_nat

/-- A computed map applied to the padded input, with fuel exponential in |z|. -/
theorem pad_comp (P : List Bool -> Prop) (h : List Bool -> List Bool) (c : CompF P h) :
    Exists fun Fs : List (List Ins) => Exists fun cf : PE => forall z, P (padE z) -> forall t,
      (13 * pow2 z.length + 11 * z.length + 6) + pe cf (padE z).length <= t ->
      frun Fs t z = some (h (padE z)) :=
  match c with
  | Exists.intro Fs (Exists.intro cf hF) => by
    refine Exists.intro ([padP] ++ Fs) (Exists.intro cf (fun z hz t ht => ?_))
    have ⟨m, hm, ha⟩ := le_sub_add _ _ t ht
    rw [frun_pad Fs z t ha, hm]
    exact frun_mono_add Fs _ (padE z) _ (hF (padE z) (h (padE z)) (And.intro hz rfl)) m

end Found.Pnp278

#print axioms Found.Pnp278.tr_app_len
#print axioms Found.Pnp278.padE_len
#print axioms Found.Pnp278.frun_pad
#print axioms Found.Pnp278.le_sub_add
#print axioms Found.Pnp278.pad_comp
