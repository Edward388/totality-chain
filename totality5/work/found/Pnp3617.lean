/-
  T330 piece 3617. found/Pnp3617 -- H67 route (i), step 8f-7w (path P6, start state): the level item as one program.
  The item of level m in the seedless start state is iP L l m (Pnp3612). The map hI reads m, L, l from the lengths of
  the first three fields of its input and builds iP L l m from them with unary sums and products (cf_hI), so on
  enc 1^m (enc 1^L (enc 1^l [])) it is exactly iP L l m (hI_val). The length of an item is given in closed form
  (len_iP), for the length bound of the seed list.
    * fm, fL, fl, hI, cf_hI, hI_val, len_iP.
  CIC dependence: none.
-/
import found.Pnp3616
import found.Pnp3612
import found.Pnp3343
namespace Found.Pnp3617
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3610 (lwF)
open Found.Pnp3612 (RnF iP)

def fm (z : List Bool) : Nat := (fET z).length
def fL (z : List Bool) : Nat := (fET (sET z)).length
def fl (z : List Bool) : Nat := (fET (sET (sET z))).length

/-- the item builder. -/
def hI (z : List Bool) : List Bool := iP (fL z) (fl z) (fm z)

theorem cf_hI : CompF (fun _ => True) hI := by
  have cm : CompF (fun _ => True) (fun z => tr (fm z)) :=
    cf_comp _ (fun _ => True) fET (fun y => tr y.length) cf_fET (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cs : CompF (fun _ => True) (fun z => fET (sET z)) := cf_comp _ (fun _ => True) sET fET cf_sET cf_fET (fun _ _ => True.intro)
  have css : CompF (fun _ => True) (fun z => fET (sET (sET z))) :=
    cf_comp _ (fun _ => True) sET (fun z => fET (sET z)) cf_sET cs (fun _ _ => True.intro)
  have cL : CompF (fun _ => True) (fun z => tr (fL z)) :=
    cf_comp _ (fun _ => True) (fun z => fET (sET z)) (fun y => tr y.length) cs (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cl : CompF (fun _ => True) (fun z => tr (fl z)) :=
    cf_comp _ (fun _ => True) (fun z => fET (sET (sET z))) (fun y => tr y.length) css (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have c1 : CompF (fun _ => True) (fun z => tr (fl z * fL z)) := Found.Pnp3343.cfm _ fl fL cl cL
  have c2 : CompF (fun _ => True) (fun z => tr (fl z * fL z + 1)) :=
    Found.Pnp3343.cfa _ (fun z => fl z * fL z) (fun _ => 1) c1 (Found.Pnp3343.cfk _ 1)
  have c3 : CompF (fun _ => True) (fun z => tr (fm z * (fl z * fL z + 1))) :=
    Found.Pnp3343.cfm _ fm (fun z => fl z * fL z + 1) cm c2
  have c4 : CompF (fun _ => True) (fun z => tr (lwF (fl z) (fL z) (fm z))) :=
    Found.Pnp3343.cfa _ (fun z => fm z * (fl z * fL z + 1)) fm c3 cm
  have c5 : CompF (fun _ => True) (fun z => tr (lwF (fl z) (fL z) (fm z) + 1)) :=
    Found.Pnp3343.cfa _ (fun z => lwF (fl z) (fL z) (fm z)) (fun _ => 1) c4 (Found.Pnp3343.cfk _ 1)
  have c6 : CompF (fun _ => True) (fun z => tr (RnF (fl z) (fL z) (fm z))) :=
    Found.Pnp3343.cfm _ (fun z => lwF (fl z) (fL z) (fm z) + 1) (fun z => lwF (fl z) (fL z) (fm z)) c5 c4
  have cN := Found.Pnp271.cf_const (fun _ : List Bool => True) []
  exact cf_cons2 _ _ _ cm (cf_cons2 _ _ _ c3 (cf_cons2 _ _ _ c4 (cf_cons2 _ _ _ (cf_cons2 _ _ _ c6 c6) cN)))

theorem hI_val (m L l : Nat) : hI (enc (tr m) (enc (tr L) (enc (tr l) []))) = iP L l m := by
  show iP (fET (sET (enc (tr m) (enc (tr L) (enc (tr l) []))))).length
      (fET (sET (sET (enc (tr m) (enc (tr L) (enc (tr l) [])))))).length
      (fET (enc (tr m) (enc (tr L) (enc (tr l) [])))).length = _
  rw [sET_enc, sET_enc, fET_enc, fET_enc, fET_enc, tr_len, tr_len, tr_len]

/-- **the length of an item.** -/
theorem len_iP (L l m : Nat) : (iP L l m).length =
    m + m + 2 + (m * (l * L + 1) + m * (l * L + 1) + 2 + (lwF l L m + lwF l L m + 2 +
      ((RnF l L m + RnF l L m + 2 + RnF l L m) + (RnF l L m + RnF l L m + 2 + RnF l L m) + 2 + 0))) := by
  show (enc (tr m) (enc (tr (m * (l * L + 1))) (enc (tr (lwF l L m)) (enc (enc (tr (RnF l L m)) (tr (RnF l L m))) [])))).length = _
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len, tr_len, tr_len]
  rfl

end Found.Pnp3617

#print axioms Found.Pnp3617.cf_hI
#print axioms Found.Pnp3617.hI_val
#print axioms Found.Pnp3617.len_iP
