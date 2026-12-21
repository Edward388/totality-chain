/-
  T330 piece 2194. found/Pnp2194 -- a capped power of two is computed (4th cell, hNo step H9: the witness
  length 2^m of the advice-bit language is used only when 2^m <= |u|, and V must stay polynomial on every
  input).

  capN c v is v cut at c (the length of tk c (tr v)); it is v when v <= c and c when c <= v (cap_le, cap_ge).
  pwC c m doubles m times from 1, cutting at c each time; it is 2^m when 2^m <= c (pw_le) and c when
  c < 2^m (pw_gt). The doubling step on unary strings is computed, so pwC is computed (cf_pwC); the witness
  length wlC c m = 2^m when 2^m <= c and 0 otherwise is computed as a selection (wl_le, wl_gt, cf_wlC).
    * capN, tk_tr_le, tk_tr_ge, cap_le, cap_ge, pwC, pw_le, pw_gt, gP, gP_val, iterP, cf_pwC, wlC, wl_le, wl_gt,
      cf_wlC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2193
import lib.Semi

namespace Found.Pnp2194

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono)
open Found.Pnp2181 (sEkT fldT cf_fldT cf_sEkT fldT_enc0 fldT_encS sEkT_encS)
open Found.Pnp241 (selE sel_le sel_gt)

def capN (c v : Nat) : Nat := (tk c (tr v)).length

theorem tk_tr_le : forall (c v : Nat), v <= c -> tk c (tr v) = tr v
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | c + 1, v + 1, h => congrArg (List.cons true) (tk_tr_le c v (Nat.le_of_succ_le_succ h))

theorem tk_tr_ge : forall (c v : Nat), c <= v -> tk c (tr v) = tr c
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | c + 1, v + 1, h => congrArg (List.cons true) (tk_tr_ge c v (Nat.le_of_succ_le_succ h))

theorem cap_le (c v : Nat) (h : v <= c) : capN c v = v := by
  unfold capN
  rw [tk_tr_le c v h, Found.Owf147.tr_len]

theorem cap_ge (c v : Nat) (h : c <= v) : capN c v = c := by
  unfold capN
  rw [tk_tr_ge c v h, Found.Owf147.tr_len]

def pwC (c : Nat) : Nat -> Nat
  | 0 => capN c 1
  | m + 1 => capN c (pwC c m + pwC c m)

theorem pow_succ' (m : Nat) : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
  show 2 ^ m * 2 = 2 ^ m + 2 ^ m
  lib_nat

theorem one_le_pow : forall m : Nat, 1 <= 2 ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => by rw [pow_succ']; exact Nat.le_trans (one_le_pow m) (Nat.le_add_right _ _)

theorem pw_le (c : Nat) : forall m : Nat, 2 ^ m <= c -> pwC c m = 2 ^ m
  | 0, h => cap_le c 1 h
  | m + 1, h => by
    have hm : 2 ^ m <= c := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (pow_succ' m).symm) h)
    show capN c (pwC c m + pwC c m) = 2 ^ (m + 1)
    rw [pw_le c m hm, <- pow_succ']
    exact cap_le c _ h

theorem pw_gt (c : Nat) : forall m : Nat, c < 2 ^ m -> pwC c m = c
  | 0, h => cap_ge c 1 (Nat.le_of_lt_succ (show c < 1 + 1 from Nat.lt_trans h (Nat.lt_succ_self 1)))
  | m + 1, h => by
    show capN c (pwC c m + pwC c m) = c
    cases Nat.decLe (2 ^ m) c with
    | isTrue hm =>
      rw [pw_le c m hm, <- pow_succ']
      exact cap_ge c _ (Nat.le_of_lt h)
    | isFalse hm =>
      rw [pw_gt c m (Nat.lt_of_not_le hm)]
      exact cap_ge c _ (Nat.le_add_right c c)

/-- The doubling step on enc (tr x) (tr c). -/
def gP (s : List Bool) : List Bool := enc (tk (sEkT 1 s).length (fldT 0 s ++ fldT 0 s)) (sEkT 1 s)

theorem gP_val (x c : Nat) : gP (enc (tr x) (tr c)) = enc (tr (capN c (x + x))) (tr c) := by
  unfold gP capN
  rw [fldT_enc0, sEkT_encS]
  show enc (tk (tr c).length (tr x ++ tr x)) (tr c) = _
  rw [Found.Owf147.tr_len, Found.Pnp258.tr_add]
  cases Nat.decLe (x + x) c with
  | isTrue h => rw [tk_tr_le c _ h, Found.Owf147.tr_len]
  | isFalse h => rw [tk_tr_ge c _ (Nat.le_of_lt (Nat.lt_of_not_le h)), Found.Owf147.tr_len]

def pwI (c : Nat) : Nat -> Nat -> Nat
  | 0, x => x
  | m + 1, x => pwI c m (capN c (x + x))

theorem iterP' (c : Nat) : forall (m x : Nat), iterL gP m (enc (tr x) (tr c)) = enc (tr (pwI c m x)) (tr c)
  | 0, _ => rfl
  | m + 1, x => by
    show iterL gP m (gP (enc (tr x) (tr c))) = _
    rw [gP_val]
    exact iterP' c m _

theorem pwI_succ (c : Nat) : forall (m x : Nat), pwI c (m + 1) x = capN c (pwI c m x + pwI c m x)
  | 0, _ => rfl
  | m + 1, x => pwI_succ c m (capN c (x + x))

theorem pwI_pwC (c : Nat) : forall m : Nat, pwI c m (capN c 1) = pwC c m
  | 0 => rfl
  | m + 1 => by rw [pwI_succ, pwI_pwC c m]; rfl

theorem cap_le_c (c v : Nat) : capN c v <= c := by
  unfold capN
  cases Nat.decLe v c with
  | isTrue h => rw [tk_tr_le c v h, Found.Owf147.tr_len]; exact h
  | isFalse h => rw [tk_tr_ge c v (Nat.le_of_lt (Nat.lt_of_not_le h)), Found.Owf147.tr_len]; exact Nat.le_refl c

theorem pwI_le (c : Nat) : forall (m x : Nat), x <= c -> pwI c m x <= c
  | 0, _, h => h
  | m + 1, _, _ => pwI_le c m _ (cap_le_c c _)

theorem cf_pwC (R : List Bool -> Prop) (cf mf : List Bool -> Nat) (cc : CompF R (fun z => tr (cf z)))
    (cm : CompF R (fun z => tr (mf z))) (P : PE) (hb : forall z, R z -> cf z <= pe P z.length) :
    CompF R (fun z => tr (pwC (cf z) (mf z))) := by
  have cS : CompF (fun _ => True) gP := by
    have c0 := cf_fldT 0
    have c1 := cf_sEkT 1
    have cL : CompF (fun _ => True) (fun s => tr (sEkT 1 s).length) := Found.Pnp1023.cf_lenOf _ _ c1
    have cT := Found.Owf275.cf_tk2 (fun _ => True) _ (fun s => fldT 0 s ++ fldT 0 s) cL
      (Found.Owf274.cf_app2 _ _ _ c0 c0) (fun s => (sEkT 1 s).length) (fun _ _ => rfl)
    exact Found.Owf274.cf_cons2 _ _ _ cT c1
  have c1 : CompF R (fun z => tr (capN (cf z) 1)) := by
    have cT := Found.Owf275.cf_tk2 R _ (fun _ => tr 1) cc (Found.Owf274.cf_one R) cf (fun _ _ => rfl)
    exact cf_ext R _ _ cT (fun z _ => by
      unfold capN
      cases Nat.decLe 1 (cf z) with
      | isTrue h => rw [tk_tr_le _ _ h, Found.Owf147.tr_len]
      | isFalse h => rw [tk_tr_ge _ _ (Nat.le_of_lt (Nat.lt_of_not_le h)), Found.Owf147.tr_len])
  have cX : CompF R (fun z => enc (tr (capN (cf z) 1)) (tr (cf z))) := Found.Owf274.cf_cons2 _ _ _ c1 cc
  have cI := Found.Owf229.cf_iterG R (fun _ => True) gP _ (fun z => tr (mf z)) mf cS cX cm (fun _ _ => rfl)
    (.add (.mul (.c 3) P) (.c 2)) (fun z hz i _ => by
      refine And.intro True.intro ?_
      rw [iterP', Found.Owf140.enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len]
      have h1 : pwI (cf z) i (capN (cf z) 1) <= cf z := pwI_le _ _ _ (cap_le_c _ _)
      have s : pwI (cf z) i (capN (cf z) 1) + pwI (cf z) i (capN (cf z) 1) + 2 + cf z <= cf z + cf z + 2 + cf z :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h1 h1) 2) _
      refine Nat.le_trans s ?_
      have e : cf z + cf z + 2 + cf z = 3 * cf z + 2 := by lib_nat
      rw [e]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 (hb z hz)) 2)
  have cF := cf_comp R (fun _ => True) _ (fldT 0) cI (cf_fldT 0) (fun _ _ => True.intro)
  exact cf_ext R _ _ cF (fun z _ => by rw [iterP', fldT_enc0, pwI_pwC])

/-- The witness length: 2^m when 2^m <= c, else 0. -/
def wlC (c m : Nat) : Nat := (selE (tr (pwC (c + 1) m)) [] (pwC (c + 1) m) c).length

theorem wl_le (c m : Nat) (h : 2 ^ m <= c) : wlC c m = 2 ^ m := by
  unfold wlC
  have hp : pwC (c + 1) m = 2 ^ m := pw_le (c + 1) m (Nat.le_trans h (Nat.le_succ c))
  rw [hp, sel_le _ _ _ _ h, Found.Owf147.tr_len]

theorem wl_gt (c m : Nat) (h : c < 2 ^ m) : wlC c m = 0 := by
  unfold wlC
  cases Nat.decLe (2 ^ m) (c + 1) with
  | isTrue h1 =>
    rw [pw_le (c + 1) m h1, sel_gt _ _ _ _ h]
    rfl
  | isFalse h1 =>
    rw [pw_gt (c + 1) m (Nat.lt_of_not_le h1), sel_gt _ _ _ _ (Nat.lt_succ_self c)]
    rfl

theorem cf_wlC (R : List Bool -> Prop) (cf mf : List Bool -> Nat) (cc : CompF R (fun z => tr (cf z)))
    (cm : CompF R (fun z => tr (mf z))) (P : PE) (hb : forall z, R z -> cf z + 1 <= pe P z.length) :
    CompF R (fun z => tr (wlC (cf z) (mf z))) := by
  have cc1 : CompF R (fun z => tr (cf z + 1)) := Found.Pnp267.cf_add R cf (fun _ => 1) cc (Found.Owf274.cf_one R)
  have cp := cf_pwC R (fun z => cf z + 1) mf cc1 cm P hb
  have cN : CompF R (fun _ => ([] : List Bool)) := Found.Owf222.cf_nil R
  have cS := Found.Owf283.cf_selS R _ _ (fun z => pwC (cf z + 1) (mf z)) cf cp cN cp cc
  refine cf_ext R _ _ (Found.Pnp1023.cf_lenOf R _ cS) (fun z _ => ?_)
  show tr (wlC (cf z) (mf z)) = tr (selE (tr (pwC (cf z + 1) (mf z))) [] (pwC (cf z + 1) (mf z)) (cf z)).length
  rfl

end Found.Pnp2194

#print axioms Found.Pnp2194.capN
#print axioms Found.Pnp2194.tk_tr_le
#print axioms Found.Pnp2194.tk_tr_ge
#print axioms Found.Pnp2194.cap_le
#print axioms Found.Pnp2194.cap_ge
#print axioms Found.Pnp2194.pwC
#print axioms Found.Pnp2194.pow_succ'
#print axioms Found.Pnp2194.one_le_pow
#print axioms Found.Pnp2194.pw_le
#print axioms Found.Pnp2194.pw_gt
#print axioms Found.Pnp2194.gP
#print axioms Found.Pnp2194.gP_val
#print axioms Found.Pnp2194.pwI
#print axioms Found.Pnp2194.iterP'
#print axioms Found.Pnp2194.pwI_succ
#print axioms Found.Pnp2194.pwI_pwC
#print axioms Found.Pnp2194.cap_le_c
#print axioms Found.Pnp2194.pwI_le
#print axioms Found.Pnp2194.cf_pwC
#print axioms Found.Pnp2194.wlC
#print axioms Found.Pnp2194.wl_le
#print axioms Found.Pnp2194.wl_gt
#print axioms Found.Pnp2194.cf_wlC
