/-
  T330 piece 965. found/Pnp965 -- the second part of a pair on every string (route (a)-3, CVP in
  P_RM, step 14: Pnp261 computes the first part fET of enc x w on every string; the second part is
  the string after the first 2 |x| + 2 bits, also computed on every string).

  sET z drops 2 |fET z| + 2 bits of z. sET (enc x w) = w (sET_enc), and sET is computed on every
  string (cf_sET).
    * sET; dp_dbl, sET_enc, cf_sET.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp261
import found.Pnp271
import found.Pnp322

namespace Found.Pnp965

open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf37 (dp)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_app2)
open Found.Owf275 (cf_dp2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp258 (tr_add)

def sET (z : List Bool) : List Bool := dp ((fET z).length + (fET z).length + 2) z

theorem dp_dbl (x w : List Bool) : dp (x.length + x.length + 2) (enc x w) = w := by
  have e : enc x w = (dbl x ++ [true, true]) ++ w := by
    show dbl x ++ true :: true :: w = _
    rw [Found.Owf140.app_assoc']
    rfl
  have l : (dbl x ++ [true, true]).length = x.length + x.length + 2 := by
    rw [Found.Pnp314.len_app, Found.Pnp322.len_dbl]
    rfl
  rw [e, <- l]
  exact Found.Owf41.dp_app _ _

theorem sET_enc (x w : List Bool) : sET (enc x w) = w := by
  show dp ((fET (enc x w)).length + (fET (enc x w)).length + 2) (enc x w) = w
  rw [fET_enc]
  exact dp_dbl x w

theorem cf_sET : CompF (fun _ => True) sET := by
  have cL : CompF (fun _ => True) (fun z => tr (fET z).length) :=
    cf_comp (fun _ => True) (fun _ => True) fET (fun y => tr y.length) cf_fET (cf_len _) (fun _ _ => True.intro)
  have cN : CompF (fun _ => True) (fun z => tr (fET z).length ++ tr (fET z).length ++ tr 2) :=
    cf_app2 _ _ _ (cf_app2 _ _ _ cL cL) (Found.Pnp271.cf_const _ (tr 2))
  exact cf_dp2 (fun _ => True) _ (fun z => z) cN (Found.Owf219.cf_id _)
    (fun z => (fET z).length + (fET z).length + 2) (fun z _ => by rw [tr_add, tr_add])

end Found.Pnp965

#print axioms Found.Pnp965.dp_dbl
#print axioms Found.Pnp965.sET_enc
#print axioms Found.Pnp965.cf_sET
