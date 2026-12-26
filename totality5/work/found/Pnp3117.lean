/-
  T330 piece 3117. found/Pnp3117 -- H67 route (i), MagU piece MU3c-28b-1: the threshold query as one program.
  The loop of Pnp3115 asks HitL on qT thr w, a fixed yes-input or no-input chosen by a threshold thr w. Here thr is
  computed under the hypothesis NP_RM in P_RM (NPinP, a theorem hypothesis, never an axiom): a computable map qs gives,
  from w, a coded list of query strings with a shared context, the map program of Pnp3037 (cf_ansM) answers HitL on each
  of them, popc counts the yes-answers in unary (Owf304), and the selection program of Pnp1010 compares the count with
  a computable threshold hhF w. So qT (thrQ qs hhF) is computed by one program (cf_qT_thr), and when qs w codes the list
  xs its threshold is hhF w <= the number of strings of xs in HitL (thrQ_val).
    * qx, qx_enc, cf_qx, thrQ, cond_sel, cf_qT_thr, mapB_ext, mapB_qx, thrQ_val.
  CIC dependence: none.
-/
import found.Pnp3115
import found.Pnp3037
import found.Pnp2197
import found.Owf304
import found.Pnp1010
namespace Found.Pnp3117
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf304 (popc cf_popc)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp614 (cList)
open Found.Pnp1001 (mapR RM)
open Found.Pnp3035 (NPinP)
open Found.Pnp2676 (HitL)
open Found.Pnp3037 (ansH mapB ansM_val)

/-- the query string inside a map element enc c (enc x []). -/
def qx (z : List Bool) : List Bool := fET (sET z)

theorem qx_enc (c x : List Bool) : qx (enc c (enc x [])) = x := by
  unfold qx
  rw [sET_enc, fET_enc]

theorem cf_qx : CompF Found.Pnp267.T qx :=
  cf_comp (fun _ => True) (fun _ => True) sET fET cf_sET cf_fET (fun _ _ => True.intro)

/-- the threshold: at least hhF w of the listed query strings are in HitL. -/
def thrQ (qs : List Bool -> List Bool) (hhF : List Bool -> Nat) (z : List Bool) : Bool :=
  Nat.ble (hhF z) (popc (mapR (ansH qx) [] (qs z)))

theorem cond_sel (a b : Nat) (X Y : List Bool) : cond (Nat.ble a b) X Y = selE X Y a b := by
  cases Nat.decLe a b with
  | isTrue h => rw [sel_le _ _ _ _ h, Nat.ble_eq_true_of_le h]; rfl
  | isFalse h =>
    rw [sel_gt _ _ _ _ (Nat.lt_of_not_le h)]
    cases hh : Nat.ble a b with
    | true => exact absurd (Nat.le_of_ble_eq_true hh) h
    | false => rfl

/-- **the threshold query by one program under NPinP.** -/
theorem cf_qT_thr (hp : NPinP) (P : List Bool -> Prop) (qs : List Bool -> List Bool) (hhF : List Bool -> Nat)
    (Bh : Found.Pnp3.PE) (cqs : CompF P qs) (chh : CompF P (fun z => tr (hhF z)))
    (hRM : forall z, P z -> RM Found.Pnp267.T (fun _ => True) (ansH qx) Bh (qs z)) :
    CompF P (Found.Pnp3115.qT (thrQ qs hhF)) := by
  have cA : CompF P (fun z => mapR (ansH qx) [] (qs z)) :=
    cf_comp P _ qs _ cqs (Found.Pnp3037.cf_ansM hp qx cf_qx Bh) hRM
  have cC : CompF P (fun z => tr (popc (mapR (ansH qx) [] (qs z)))) :=
    cf_comp P (fun _ => True) _ _ cA (cf_popc _) (fun _ _ => True.intro)
  exact cf_ext P _ _ (Found.Pnp1010.cf_sel P (fun _ => Found.Pnp3115.yI) (fun _ => Found.Pnp3115.nI) hhF
      (fun z => popc (mapR (ansH qx) [] (qs z)))
      (Found.Pnp271.cf_const P _) (Found.Pnp271.cf_const P _) chh cC)
    (fun z _ => cond_sel _ _ _ _)

theorem mapB_ext (g h : List Bool -> Bool) (e : forall x, g x = h x) : forall xs : List (List Bool), mapB g xs = mapB h xs
  | [] => rfl
  | x :: xs => by
    show g x :: mapB g xs = h x :: mapB h xs
    rw [e x, mapB_ext g h e xs]

theorem mapB_qx (c : List Bool) (xs : List (List Bool)) :
    mapB (fun x => HitL (qx (enc c (enc x [])))) xs = mapB HitL xs :=
  mapB_ext _ _ (fun x => congrArg HitL (qx_enc c x)) xs

/-- **the value**: when qs w codes the list xs, the threshold counts the strings of xs in HitL. -/
theorem thrQ_val (qs : List Bool -> List Bool) (hhF : List Bool -> Nat) (z c : List Bool) (xs : List (List Bool))
    (hq : qs z = enc c (enc (cList (fun x => x) xs) [])) :
    thrQ qs hhF z = Nat.ble (hhF z) (popc (mapB HitL xs)) := by
  unfold thrQ
  rw [hq, ansM_val, mapB_qx]

end Found.Pnp3117

#print axioms Found.Pnp3117.qx_enc
#print axioms Found.Pnp3117.cf_qx
#print axioms Found.Pnp3117.cond_sel
#print axioms Found.Pnp3117.cf_qT_thr
#print axioms Found.Pnp3117.mapB_ext
#print axioms Found.Pnp3117.mapB_qx
#print axioms Found.Pnp3117.thrQ_val
