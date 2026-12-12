/-
  T330 piece 281. found/Pnp281 -- an exponential time hierarchy for register machines (route W,
  step W4b).

  On a padded input w = 1^(2^|x|) 0 x (Pnp278.padE) the clock lead w is 2^|x| and the simulated
  input dp 1 (dp (lead w) w) is x. The language LX x = outBit (dgG lead Xp (padE x)) is computed
  by the staged program padP :: Fs with fuel 13 * 2^|x| + 11 |x| + 6 + pe cf (2^|x| + |x| + 1),
  i.e. in time 2^(O(|x|)) (lx_in), and no register program decides it within 2^|x| steps
  (lx_out, by Pnp280.diag_valG at x = xD D []).
    * Xp, lead_pad, xp_pad, cf_Xp, LX, lx_in, lx_out, exp_hierarchy.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp280

namespace Found.Pnp281

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf125 (frun)
open Found.Owf219 (CompF cf_id)
open Found.Owf274 (cf_one)
open Found.Owf275 (cf_dp2)
open Found.Owf308 (lead cf_lead)
open Found.Owf4 (outBit)
open Found.Pnp278 (padE pad_comp padE_len)
open Found.Pnp279 (dgG cf_dgG)
open Found.Pnp280 (DecT diag_valG)

def Xp (w : List Bool) : List Bool := dp 1 (dp (lead w) w)

theorem lead_tr (l : List Bool) : forall n : Nat, lead (tr n ++ false :: l) = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (lead_tr l n)

theorem lead_pad (x : List Bool) : lead (padE x) = pow2 x.length := lead_tr x (pow2 x.length)

theorem xp_pad (x : List Bool) : Xp (padE x) = x := by
  show dp 1 (dp (lead (padE x)) (tr (pow2 x.length) ++ false :: x)) = x
  rw [lead_pad, Found.Pnp259.dp_tr]
  exact Found.Pnp240.dp0 x

theorem cf_Xp : CompF (fun _ => True) Xp := by
  have cK : CompF (fun _ => True) (fun x => tr (lead x)) := cf_lead _
  have d1 : CompF (fun _ => True) (fun x => dp (lead x) x) :=
    cf_dp2 _ (fun x => tr (lead x)) (fun x => x) cK (cf_id _) lead (fun _ _ => rfl)
  exact cf_dp2 _ (fun _ => tr 1) _ (cf_one _) d1 (fun _ => 1) (fun _ _ => rfl)

/-- The exponential diagonal language. -/
def LX (x : List Bool) : Bool := outBit (dgG lead Xp (padE x))

/-- LX is computed in time 2^(O(|x|)): the padding stage followed by a polynomial computation. -/
theorem lx_in : Exists fun Fs : List (List Ins) => Exists fun cf : PE => forall x t,
    (13 * pow2 x.length + 11 * x.length + 6) + pe cf (pow2 x.length + (x.length + 1)) <= t ->
    frun Fs t x = some (dgG lead Xp (padE x)) /\ outBit (dgG lead Xp (padE x)) = LX x := by
  have ⟨Fs, cf, h⟩ := pad_comp (fun _ => True) (dgG lead Xp) (cf_dgG lead Xp (cf_lead _) cf_Xp)
  refine Exists.intro Fs (Exists.intro cf (fun x t ht => And.intro ?_ rfl))
  rw [<- padE_len] at ht
  exact h x True.intro t ht

/-- No register program decides LX within 2^|x| steps. -/
theorem lx_out (D : List Ins) (hD : DecT D pow2 LX) : False := by
  let x := Found.Pnp259.xD D []
  have hv := diag_valG lead Xp D pow2 LX hD (padE x) [] (xp_pad x) (Nat.le_of_eq (lead_pad x).symm)
  exact Found.Pnp259.not_self (LX x) hv

theorem exp_hierarchy : (Exists fun Fs : List (List Ins) => Exists fun cf : PE => forall x t,
    (13 * pow2 x.length + 11 * x.length + 6) + pe cf (pow2 x.length + (x.length + 1)) <= t ->
    Exists fun y => frun Fs t x = some y /\ outBit y = LX x) /\
    forall D : List Ins, DecT D pow2 LX -> False := by
  have ⟨Fs, cf, h⟩ := lx_in
  exact And.intro (Exists.intro Fs (Exists.intro cf (fun x t ht =>
    Exists.intro _ (And.intro (h x t ht).1 (h x t ht).2)))) lx_out

end Found.Pnp281

#print axioms Found.Pnp281.lead_tr
#print axioms Found.Pnp281.lead_pad
#print axioms Found.Pnp281.xp_pad
#print axioms Found.Pnp281.cf_Xp
#print axioms Found.Pnp281.lx_in
#print axioms Found.Pnp281.lx_out
#print axioms Found.Pnp281.exp_hierarchy
