/-
  T330 piece 266. found/Pnp266 -- the lenient reading of the diagonal inputs (route V2d, part 1:
  material for the nondeterministic time hierarchy).

  Every string x is read as a code c = cE x (Pnp258: the bits after 1^k 0, k = lead x, cut to k)
  and a count n = nE x (the length of what follows the code). The standard input with code c and
  count n is zc c n = 1^|c| 0 c 1^n, and it is read back as (c, n); its length grows by one with
  n. The certificate part of enc z w is read on every string as wR x = dp (2 + 2|fET x|) x.
  All these maps are computed (CompF).
    * zc, nE, cE_zc, nE_zc, len_zc, len_zc_succ, cf_nE, cf_false, cf_zc;
    * dp_appk, wR, wR_enc, cf_wR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp265
import found.Pnp262

namespace Found.Pnp266

open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF cf_comp cf_ext cf_id)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_one cf_app2)
open Found.Owf275 (cf_dp2)
open Found.Owf308 (lead cf_lead)
open Found.Pnp238 (unC app_assoc')
open Found.Pnp240 (dp0)
open Found.Pnp244 (tk_app)
open Found.Pnp247 (lead_unC)
open Found.Pnp253 (trk)
open Found.Pnp258 (cE tr_add)
open Found.Pnp259 (dp_tr)
open Found.Pnp261 (fET fET_enc cf_fET)

/-- The standard input with code c and count n. -/
def zc (c : List Bool) (n : Nat) : List Bool := unC c.length ++ (c ++ tr n)

/-- The count: the length of what follows the code. -/
def nE (x : List Bool) : Nat := (dp (lead x) (dp 1 (dp (lead x) x))).length

theorem cE_zc (c : List Bool) (n : Nat) : cE (zc c n) = c := by
  have hl : lead (zc c n) = c.length := lead_unC _ _
  show tk (lead (zc c n)) (dp 1 (dp (lead (zc c n)) (zc c n))) = c
  rw [hl]
  show tk c.length (dp 1 (dp c.length ((tr c.length ++ [false]) ++ (c ++ tr n)))) = c
  rw [app_assoc', dp_tr]
  show tk c.length (dp 0 (c ++ tr n)) = c
  rw [dp0, tk_app]

theorem nE_zc (c : List Bool) (n : Nat) : nE (zc c n) = n := by
  have hl : lead (zc c n) = c.length := lead_unC _ _
  show (dp (lead (zc c n)) (dp 1 (dp (lead (zc c n)) (zc c n)))).length = n
  rw [hl]
  show (dp c.length (dp 1 (dp c.length ((tr c.length ++ [false]) ++ (c ++ tr n))))).length = n
  rw [app_assoc', dp_tr]
  show (dp c.length (dp 0 (c ++ tr n))).length = n
  rw [dp0, Found.Owf41.dp_app, tr_len]

theorem len_zc (c : List Bool) (n : Nat) : (zc c n).length = (c.length + 1) + (c.length + n) := by
  unfold zc unC
  rw [Found.Owf13.len_app', Found.Owf13.len_app', Found.Owf13.len_app', tr_len, tr_len]
  rfl

theorem len_zc_succ (c : List Bool) (n : Nat) : (zc c (n + 1)).length = (zc c n).length + 1 := by
  rw [len_zc, len_zc]
  rfl

theorem cf_nE : CompF (fun _ => True) (fun x => tr (nE x)) := by
  have cK : CompF (fun _ => True) (fun x => tr (lead x)) := cf_lead _
  have d1 : CompF (fun _ => True) (fun x => dp (lead x) x) :=
    cf_dp2 _ (fun x => tr (lead x)) (fun x => x) cK (cf_id _) lead (fun _ _ => rfl)
  have d2 : CompF (fun _ => True) (fun x => dp 1 (dp (lead x) x)) :=
    cf_dp2 _ (fun _ => tr 1) _ (cf_one _) d1 (fun _ => 1) (fun _ _ => rfl)
  have d3 : CompF (fun _ => True) (fun x => dp (lead x) (dp 1 (dp (lead x) x))) :=
    cf_dp2 _ (fun x => tr (lead x)) _ cK d2 lead (fun _ _ => rfl)
  exact cf_comp _ (fun _ => True) _ (fun y => tr y.length) d3 (cf_len _) (fun _ _ => True.intro)

theorem cf_false (P : List Bool -> Prop) : CompF P (fun _ => [false]) :=
  cf_ext P _ _ (cf_comp P Found.Owf220.IsU (fun _ => tr 1) (fun y => Found.Owf20.zs y.length) (cf_one P)
    Found.Owf280.cf_zsU (fun _ _ => Exists.intro 1 rfl)) (fun _ _ => rfl)

theorem cf_zc (P : List Bool -> Prop) (cF : List Bool -> List Bool) (nF : List Bool -> Nat)
    (c1 : CompF P cF) (c2 : CompF P (fun x => tr (nF x))) : CompF P (fun x => zc (cF x) (nF x)) := by
  have cL : CompF P (fun x => tr (cF x).length) :=
    cf_comp P (fun _ => True) cF (fun y => tr y.length) c1 (cf_len _) (fun _ _ => True.intro)
  exact cf_app2 P _ _ (cf_app2 P _ _ cL (cf_false P)) (cf_app2 P _ _ c1 c2)

theorem dp_appk : forall (u s : List Bool) (k : Nat), dp (k + u.length) (u ++ s) = dp k s
  | [], _, _ => rfl
  | _ :: u, s, k => dp_appk u s k

/-- The certificate part of enc z w, read on every string. -/
def wR (x : List Bool) : List Bool := dp (2 + ((fET x).length + (fET x).length)) x

theorem wR_enc (z w : List Bool) : wR (enc z w) = w := by
  unfold wR
  rw [fET_enc]
  show dp (2 + (z.length + z.length)) (dbl z ++ (true :: true :: w)) = w
  rw [<- Found.Owf140.dbl_len z, dp_appk]
  exact dp0 w

theorem cf_wR : CompF (fun _ => True) wR := by
  have cL : CompF (fun _ => True) (fun x => tr (fET x).length) :=
    cf_comp _ (fun _ => True) fET (fun y => tr y.length) cf_fET (cf_len _) (fun _ _ => True.intro)
  have cI : CompF (fun _ => True) (fun x => tr (2 + ((fET x).length + (fET x).length))) :=
    cf_ext _ _ _ (cf_app2 _ _ _ (trk _ 2) (cf_app2 _ _ _ cL cL)) (fun x _ => by rw [tr_add, tr_add])
  exact cf_dp2 _ _ (fun x => x) cI (cf_id _) (fun x => 2 + ((fET x).length + (fET x).length)) (fun _ _ => rfl)

end Found.Pnp266

#print axioms Found.Pnp266.cE_zc
#print axioms Found.Pnp266.nE_zc
#print axioms Found.Pnp266.len_zc
#print axioms Found.Pnp266.len_zc_succ
#print axioms Found.Pnp266.cf_nE
#print axioms Found.Pnp266.cf_false
#print axioms Found.Pnp266.cf_zc
#print axioms Found.Pnp266.dp_appk
#print axioms Found.Pnp266.wR_enc
#print axioms Found.Pnp266.cf_wR
