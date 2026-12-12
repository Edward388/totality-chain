/-
  T330 piece 618. found/Pnp618 -- the rest of a pair is computed on every string (route W,
  algorithmic side: walking a list code past its end, as the clause loops of the search step do).

  Owf219.cf_drop computes sE only on strings enc x w; Pnp261.cf_fET computes fE everywhere. On
  every string, sE z drops twice the length of fE z plus 2 bits (sE_dp: on the terminated pairs
  this is the doubled part and the mark, otherwise both sides are empty). Hence sET z =
  dp (2 |fET z| + 2) z is computed on every string (cf_sET) and equals sE z (sET_val).
    * sET;
    * dp2, ad2, sE_dp, sET_val, cf_sET.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp617
import found.Pnp261

namespace Found.Pnp618

open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF IsE fE sE unE cf_ext cf_comp)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_app2 cf_one)
open Found.Owf275 (cf_dp2)
open Found.Pnp258 (tr_add)
open Found.Pnp261 (fET fET_val cf_fET)
open Found.Pnp615 (dp0)

theorem dp2 (a b : Bool) (r : List Bool) : dp 2 (a :: b :: r) = r := dp0 r

theorem ad2 (a : Nat) : a + 1 + (a + 1) + 2 = a + a + 2 + 1 + 1 := by lib_nat

/-- sE drops the doubled first part and the mark, on every string. -/
theorem sE_dp : forall z : List Bool, sE z = dp ((fE z).length + (fE z).length + 2) z
  | [] => rfl
  | [_] => rfl
  | true :: c :: r => (dp2 true c r).symm
  | false :: c :: r => by
    show (unE r).2 = dp ((c :: (unE r).1).length + (c :: (unE r).1).length + 2) (false :: c :: r)
    show (unE r).2 = dp ((unE r).1.length + 1 + ((unE r).1.length + 1) + 2) (false :: c :: r)
    rw [ad2]
    exact sE_dp r

def sET (z : List Bool) : List Bool := dp ((fET z).length + (fET z).length + 2) z

theorem sET_val (z : List Bool) : sET z = sE z := by
  show dp ((fET z).length + (fET z).length + 2) z = sE z
  rw [fET_val]
  exact (sE_dp z).symm

/-- sE on every string. -/
theorem cf_sET : CompF (fun _ => True) sET := by
  have cL : CompF (fun _ => True) (fun z => tr (fET z).length) :=
    cf_comp (fun _ => True) (fun _ => True) fET (fun y => tr y.length) cf_fET (cf_len _) (fun _ _ => True.intro)
  have c2 : CompF (fun _ => True) (fun _ => tr 2) :=
    cf_ext _ _ _ (cf_app2 _ _ _ (cf_one _) (cf_one _)) (fun _ _ => rfl)
  have cK : CompF (fun _ => True) (fun z => tr (fET z).length ++ tr (fET z).length ++ tr 2) :=
    cf_app2 _ _ _ (cf_app2 _ _ _ cL cL) c2
  exact cf_dp2 (fun _ => True) _ (fun z => z) cK (Found.Owf219.cf_id _) (fun z => (fET z).length + (fET z).length + 2)
    (fun z _ => by rw [tr_add, tr_add])

end Found.Pnp618

#print axioms Found.Pnp618.dp2
#print axioms Found.Pnp618.ad2
#print axioms Found.Pnp618.sE_dp
#print axioms Found.Pnp618.sET_val
#print axioms Found.Pnp618.cf_sET
