/-
  T330 piece 3322. found/Pnp3322 -- chain 3, step C3-7 s4 (18t-11h-4): linear forms, the AND and OR round polynomials
  and NOT as TL terms. A linear form sums scI (a_i) (Q y_i) over the variables y_i with the coefficients a_i read from a
  (0 past its end): linG (Nat level) and linGT (a TL term over the variables, the coefficient of position i read by
  nthDT as hd (dropN i a), with i = |ys| - (|tail| + 1)); den_linGT by lin_aux, induction on the suffix with the
  dropped count. linI and linN of window 4 are linG with Q y = varI y and Q y = 1 - varI y (linI_eq, linN_eq), so
  linIT, linNT, roundIT (powI (linI ys a) k), andRST (andRS), prodRT (prodR) and orRST (orRS) read back to window 4's
  polynomials, and notIT to notI.
    * dropN, tl_drop, linG, linI_eq, linN_eq, nthDT, nrec_tl, lcase_hd, den_nthDT, coefT, coef_val, linGT, lin_aux, den_linGT, linIT, den_linIT, linNT,
      den_linNT, roundIT, den_roundIT, andRST, den_andRST, prodRT, den_prodRT, orRST, den_orRST, rprodT, rprodL, rprod_aux, den_rprodT, rprodL_congr, prodR_eq, andRS_eq, notIT, den_notIT.
  CIC dependence: none.
-/
import found.Pnp3319
import found.Pnp3304
import found.Pnp2916
import lib.acc.AccAndRS
namespace Found.Pnp3322
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (subT den_sub)
open Found.Pnp2987 (ren den_ren wk1 agree_wk1)
open Found.Pnp2989 (appT lenT den_len hdT tlT)
open Found.Pnp3150 (rh agree_rh)
open Found.Pnp3304 (wk3 agree_wk3)
open Found.Pnp3313 (cpTy cTy pTy dI decP constT varT den_varT scT den_scT mulIT den_mulIT den_appP)
open Found.Pnp3319 (oneC powIT den_powIT)
open LibAccGateI (constI varI scI mulI powI)
open LibAccRSCount (hd tl)

def dropN : Nat -> List Nat -> List Nat
  | 0, a => a
  | k + 1, a => dropN k (tl a)

theorem tl_drop : forall (k : Nat) (a : List Nat), tl (dropN k a) = dropN (k + 1) a
  | 0, _ => rfl
  | k + 1, a => tl_drop k (tl a)

/-- a linear form with coefficients from a (0 past its end). -/
def linG (Qf : Nat -> List (Int × List Nat)) : List Nat -> List Nat -> List (Int × List Nat)
  | [], _ => []
  | y :: ys, a => scI (Int.ofNat (hd a)) (Qf y) ++ linG Qf ys (tl a)

theorem linI_eq : forall (ys a : List Nat), LibAccOrRS.linI ys a = linG varI ys a
  | [], _ => rfl
  | y :: ys, a => congrArg (scI (Int.ofNat (hd a)) (varI y) ++ ·) (linI_eq ys (tl a))

theorem linN_eq : forall (ys a : List Nat),
    LibAccAndRS.linN ys a = linG (fun y => constI 1 ++ scI (-1) (varI y)) ys a
  | [], _ => rfl
  | y :: ys, a => congrArg (scI (Int.ofNat (hd a)) (constI 1 ++ scI (-1) (varI y)) ++ ·) (linN_eq ys (tl a))

variable {G : List Ty}

/-- the i-th entry of a (0 past its end). -/
def nthDT (a : Tm G (.list .nat)) (i : Tm G .nat) : Tm G .nat := hdT .zero (.natrec i a (tlT (.var .z)))

theorem nrec_tl (a : List Nat) : forall i : Nat,
    nrec a (fun _ acc => lcase [] (fun _ t => t) acc) i = dropN i a
  | 0 => rfl
  | i + 1 => by
    show lcase [] (fun _ t => t) (nrec a (fun _ acc => lcase [] (fun _ t => t) acc) i) = dropN (i + 1) a
    rw [nrec_tl a i, <- tl_drop]
    cases dropN i a with
    | nil => rfl
    | cons _ _ => rfl

theorem lcase_hd : forall l : List Nat, lcase (0 : Nat) (fun x (_ : List Nat) => x) l = hd l
  | [] => rfl
  | _ :: _ => rfl

theorem den_nthDT (a : Tm G (.list .nat)) (i : Tm G .nat) (r : Env G) :
    den (nthDT a i) r = hd (dropN (den i r) (den a r)) :=
  (congrArg (fun l : List Nat => lcase (0 : Nat) (fun x (_ : List Nat) => x) l) (nrec_tl (den a r) (den i r))).trans
    (lcase_hd _)

/-- the coefficient pair of the head of a suffix of ys. -/
def coefT (ys a : Tm G (.list .nat)) : Tm (pTy :: .nat :: .list .nat :: G) cpTy :=
  .pair (nthDT (ren a (wk3 (a := pTy) (b := .nat) (c := .list .nat)))
    (subT (ren (lenT ys) (wk3 (a := pTy) (b := .nat) (c := .list .nat))) (.succ (lenT (.var (.s (.s .z))))))) .zero

/-- the linear form over the variables ys with coefficients a, Q a term in the variable. -/
def linGT (Q : Tm (.nat :: G) pTy) (ys a : Tm G (.list .nat)) : Tm G pTy :=
  .listrec ys .nil (appT (t := cTy) (scT (coefT ys a) (ren Q (rh (a := .nat) (b := pTy)))) (.var .z))

theorem coef_val (ys a : Tm G (.list .nat)) (r : Env G) (acc : Ty.D pTy) (x : Nat) (t : List Nat) :
    dI (den (coefT ys a) (Env.cons acc (Env.cons x (Env.cons t r)))) =
      Int.ofNat (hd (dropN ((den ys r).length - (t.length + 1)) (den a r))) := by
  show Int.subNatNat (den (nthDT (ren a (wk3 (a := pTy) (b := .nat) (c := .list .nat)))
    (subT (ren (lenT ys) (wk3 (a := pTy) (b := .nat) (c := .list .nat))) (.succ (lenT (.var (.s (.s .z)))))))
      (Env.cons acc (Env.cons x (Env.cons t r)))) 0 = _
  have e1 : den (ren a (wk3 (a := pTy) (b := .nat) (c := .list .nat))) (Env.cons acc (Env.cons x (Env.cons t r))) = den a r :=
    den_ren a _ r _ (agree_wk3 (a := pTy) (b := .nat) (c := .list .nat) r acc x t)
  have e2 : den (ren (lenT ys) (wk3 (a := pTy) (b := .nat) (c := .list .nat))) (Env.cons acc (Env.cons x (Env.cons t r))) =
      (den ys r).length :=
    (den_ren (lenT ys) _ r _ (agree_wk3 (a := pTy) (b := .nat) (c := .list .nat) r acc x t)).trans (den_len ys r)
  have e3 : den (G := pTy :: .nat :: .list .nat :: G) (.succ (lenT (.var (.s (.s .z))))) (Env.cons acc (Env.cons x (Env.cons t r))) =
      t.length + 1 := congrArg Nat.succ (den_len (G := pTy :: .nat :: .list .nat :: G) (.var (.s (.s .z))) _)
  exact (LibInt.sNN_zero _).trans (congrArg Int.ofNat ((den_nthDT _ _ _).trans
    (congrArg hd (congr (congrArg dropN ((den_sub _ _ _).trans (congr (congrArg Nat.sub e2) e3))) e1))))

theorem lin_aux (Q : Tm (.nat :: G) pTy) (ys a : Tm G (.list .nat)) (r : Env G) : forall (suf : List Nat) (k : Nat),
    (den ys r).length = k + suf.length ->
    decP (lrec [] (fun x t acc => den (appT (t := cTy) (scT (coefT ys a) (ren Q (rh (a := .nat) (b := pTy)))) (.var .z))
      (Env.cons acc (Env.cons x (Env.cons t r)))) suf) =
      linG (fun y => decP (den Q (Env.cons y r))) suf (dropN k (den a r))
  | [], _, _ => rfl
  | x :: t, k, hN => by
    have hN' : (den ys r).length = (k + 1) + t.length := hN.trans (Nat.succ_add k t.length).symm
    refine (den_appP (G := pTy :: .nat :: .list .nat :: G) _ (.var .z) _).trans ?_
    have hc : (den ys r).length - (t.length + 1) = k := by
      rw [hN]; exact Found.Pnp2916.sub_of_add k (t.length + 1)
    have h1 := den_scT (G := pTy :: .nat :: .list .nat :: G) (coefT ys a) (ren Q (rh (a := .nat) (b := pTy)))
      (Env.cons (lrec [] (fun x t acc => den (appT (t := cTy) (scT (coefT ys a) (ren Q (rh (a := .nat) (b := pTy)))) (.var .z))
        (Env.cons acc (Env.cons x (Env.cons t r)))) t) (Env.cons x (Env.cons t r)))
    rw [coef_val, hc] at h1
    have h2 : decP (den (ren Q (rh (a := .nat) (b := pTy))) (Env.cons (lrec [] (fun x t acc => den (appT (t := cTy)
        (scT (coefT ys a) (ren Q (rh (a := .nat) (b := pTy)))) (.var .z)) (Env.cons acc (Env.cons x (Env.cons t r)))) t)
        (Env.cons x (Env.cons t r)))) = decP (den Q (Env.cons x r)) :=
      congrArg decP (den_ren Q (rh (a := .nat) (b := pTy)) (Env.cons x r) _ (agree_rh (G := G) (a := .nat) (b := pTy) r x _ t))
    rw [h2] at h1
    refine (congrArg (· ++ _) h1).trans ?_
    show _ = scI (Int.ofNat (hd (dropN k (den a r)))) (decP (den Q (Env.cons x r))) ++
      linG (fun y => decP (den Q (Env.cons y r))) t (tl (dropN k (den a r)))
    exact congrArg (scI (Int.ofNat (hd (dropN k (den a r)))) (decP (den Q (Env.cons x r))) ++ ·)
      ((lin_aux Q ys a r t (k + 1) hN').trans (congrArg (linG (fun y => decP (den Q (Env.cons y r))) t) (tl_drop k (den a r)).symm))

theorem den_linGT (Q : Tm (.nat :: G) pTy) (ys a : Tm G (.list .nat)) (r : Env G) :
    decP (den (linGT Q ys a) r) = linG (fun y => decP (den Q (Env.cons y r))) (den ys r) (den a r) :=
  lin_aux Q ys a r (den ys r) 0 (Nat.zero_add _).symm

def linIT (ys a : Tm G (.list .nat)) : Tm G pTy := linGT (varT (.var .z)) ys a

theorem den_linIT (ys a : Tm G (.list .nat)) (r : Env G) :
    decP (den (linIT ys a) r) = LibAccOrRS.linI (den ys r) (den a r) :=
  (den_linGT (varT (.var .z)) ys a r).trans (linI_eq (den ys r) (den a r)).symm

def notIT (P : Tm G pTy) : Tm G pTy := appT (t := cTy) (constT oneC) (scT (.pair .zero (.succ .zero)) P)

theorem den_notIT (P : Tm G pTy) (r : Env G) : decP (den (notIT P) r) = LibAccGateI.notI (decP (den P r)) := by
  refine (den_appP _ _ r).trans ?_
  refine (congrArg (decP (den (constT (G := G) oneC) r) ++ ·) (den_scT _ P r)).trans ?_
  rfl

def linNT (ys a : Tm G (.list .nat)) : Tm G pTy := linGT (notIT (varT (.var .z))) ys a

theorem den_linNT (ys a : Tm G (.list .nat)) (r : Env G) :
    decP (den (linNT ys a) r) = LibAccAndRS.linN (den ys r) (den a r) :=
  (den_linGT (notIT (varT (.var .z))) ys a r).trans (linN_eq (den ys r) (den a r)).symm

def roundIT (k : Tm G .nat) (ys a : Tm G (.list .nat)) : Tm G pTy := powIT (linIT ys a) k

theorem den_roundIT (k : Tm G .nat) (ys a : Tm G (.list .nat)) (r : Env G) :
    decP (den (roundIT k ys a) r) = LibAccOrRS.roundI (den k r) (den ys r) (den a r) := by
  refine (den_powIT _ _ r).trans ?_
  rw [den_linIT]
  rfl

/-- the product over the rounds of (1 - P a), P a term in the round a. -/
def rprodT (P : Tm (.list .nat :: G) pTy) (as : Tm G (.list (.list .nat))) : Tm G pTy :=
  .listrec as (constT oneC) (mulIT (notIT (ren P (rh (a := .list .nat) (b := pTy)))) (.var .z))

def rprodL (Pf : List Nat -> List (Int × List Nat)) : List (List Nat) -> List (Int × List Nat)
  | [] => constI 1
  | a :: as => mulI (constI 1 ++ scI (-1) (Pf a)) (rprodL Pf as)

theorem rprod_aux (P : Tm (.list .nat :: G) pTy) (r : Env G) : forall as : List (List Nat),
    decP (lrec (den (constT (G := G) oneC) r) (fun x t acc => den (mulIT (notIT (ren P (rh (a := .list .nat) (b := pTy)))) (.var .z))
      (Env.cons acc (Env.cons x (Env.cons t r)))) as) = rprodL (fun a => decP (den P (Env.cons a r))) as
  | [] => rfl
  | a :: as => by
    refine (den_mulIT (G := pTy :: .list .nat :: .list (.list .nat) :: G) _ (.var .z) _).trans ?_
    rw [den_notIT]
    show mulI (LibAccGateI.notI (decP (den (ren P (rh (a := .list .nat) (b := pTy))) (Env.cons _ (Env.cons a (Env.cons as r))))))
      (decP (lrec _ _ as)) = mulI (constI 1 ++ scI (-1) (decP (den P (Env.cons a r)))) (rprodL _ as)
    exact congr (congrArg (fun z => mulI (LibAccGateI.notI (decP z)))
      (den_ren P (rh (a := .list .nat) (b := pTy)) (Env.cons a r) _ (agree_rh (G := G) (a := .list .nat) (b := pTy) r a _ as)))
      (rprod_aux P r as)

theorem den_rprodT (P : Tm (.list .nat :: G) pTy) (as : Tm G (.list (.list .nat))) (r : Env G) :
    decP (den (rprodT P as) r) = rprodL (fun a => decP (den P (Env.cons a r))) (den as r) :=
  rprod_aux P r (den as r)

theorem rprodL_congr (Pf Pg : List Nat -> List (Int × List Nat)) (h : forall a, Pf a = Pg a) :
    forall as, rprodL Pf as = rprodL Pg as
  | [] => rfl
  | a :: as => by
    show mulI (constI 1 ++ scI (-1) (Pf a)) (rprodL Pf as) = mulI (constI 1 ++ scI (-1) (Pg a)) (rprodL Pg as)
    rw [h a, rprodL_congr Pf Pg h as]

theorem prodR_eq (k : Nat) (ys : List Nat) : forall as,
    LibAccOrRS.prodR k ys as = rprodL (fun a => LibAccOrRS.roundI k ys a) as
  | [] => rfl
  | a :: as => congrArg (mulI (constI 1 ++ scI (-1) (LibAccOrRS.roundI k ys a))) (prodR_eq k ys as)

theorem andRS_eq (k : Nat) (ys : List Nat) : forall as,
    LibAccAndRS.andRS k ys as = rprodL (fun a => powI (LibAccAndRS.linN ys a) k) as
  | [] => rfl
  | a :: as => congrArg (mulI (constI 1 ++ scI (-1) (powI (LibAccAndRS.linN ys a) k))) (andRS_eq k ys as)

/-- window 4's prodR (the product over the rounds of 1 - roundI). -/
def prodRT (k : Tm G .nat) (ys : Tm G (.list .nat)) (as : Tm G (.list (.list .nat))) : Tm G pTy :=
  rprodT (roundIT (ren k (wk1 (.list .nat))) (ren ys (wk1 (.list .nat))) (.var .z)) as

theorem den_prodRT (k : Tm G .nat) (ys : Tm G (.list .nat)) (as : Tm G (.list (.list .nat))) (r : Env G) :
    decP (den (prodRT k ys as) r) = LibAccOrRS.prodR (den k r) (den ys r) (den as r) := by
  refine (den_rprodT _ as r).trans ?_
  refine (rprodL_congr _ _ (fun a => ?_) (den as r)).trans (prodR_eq (den k r) (den ys r) (den as r)).symm
  refine (den_roundIT _ _ _ (Env.cons (t := .list .nat) a r)).trans ?_
  show LibAccOrRS.roundI (den (ren k (wk1 (.list .nat))) (Env.cons (t := .list .nat) a r)) (den (ren ys (wk1 (.list .nat))) (Env.cons (t := .list .nat) a r)) a = _
  exact (congrArg (fun u : Nat => LibAccOrRS.roundI u (den (ren ys (wk1 (.list .nat))) (Env.cons (t := .list .nat) a r)) a) (Found.Pnp2987.den_wk1 (.list .nat) k r a)).trans
    (congrArg (fun v : List Nat => LibAccOrRS.roundI (den k r) v a) (Found.Pnp2987.den_wk1 (.list .nat) ys r a))

/-- window 4's OR polynomial orRS. -/
def orRST (k : Tm G .nat) (ys : Tm G (.list .nat)) (as : Tm G (.list (.list .nat))) : Tm G pTy := notIT (prodRT k ys as)

theorem den_orRST (k : Tm G .nat) (ys : Tm G (.list .nat)) (as : Tm G (.list (.list .nat))) (r : Env G) :
    decP (den (orRST k ys as) r) = LibAccOrRS.orRS (den k r) (den ys r) (den as r) := by
  refine (den_notIT _ r).trans ?_
  rw [den_prodRT]
  rfl

/-- window 4's AND polynomial andRS. -/
def andRST (k : Tm G .nat) (ys : Tm G (.list .nat)) (as : Tm G (.list (.list .nat))) : Tm G pTy :=
  rprodT (powIT (linNT (ren ys (wk1 (.list .nat))) (.var .z)) (ren k (wk1 (.list .nat)))) as

theorem den_andRST (k : Tm G .nat) (ys : Tm G (.list .nat)) (as : Tm G (.list (.list .nat))) (r : Env G) :
    decP (den (andRST k ys as) r) = LibAccAndRS.andRS (den k r) (den ys r) (den as r) := by
  refine (den_rprodT _ as r).trans ?_
  refine (rprodL_congr _ _ (fun a => ?_) (den as r)).trans (andRS_eq (den k r) (den ys r) (den as r)).symm
  refine (den_powIT _ _ (Env.cons (t := .list .nat) a r)).trans ?_
  rw [den_linNT]
  show powI (LibAccAndRS.linN (den (ren ys (wk1 (.list .nat))) (Env.cons (t := .list .nat) a r)) a) (den (ren k (wk1 (.list .nat))) (Env.cons (t := .list .nat) a r)) = _
  exact (congrArg (fun u : List Nat => powI (LibAccAndRS.linN u a) (den (ren k (wk1 (.list .nat))) (Env.cons (t := .list .nat) a r))) (Found.Pnp2987.den_wk1 (.list .nat) ys r a)).trans
    (congrArg (fun v : Nat => powI (LibAccAndRS.linN (den ys r) a) v) (Found.Pnp2987.den_wk1 (.list .nat) k r a))

end Found.Pnp3322

#print axioms Found.Pnp3322.tl_drop
#print axioms Found.Pnp3322.linI_eq
#print axioms Found.Pnp3322.linN_eq
#print axioms Found.Pnp3322.nrec_tl
#print axioms Found.Pnp3322.lcase_hd
#print axioms Found.Pnp3322.den_nthDT
#print axioms Found.Pnp3322.coef_val
#print axioms Found.Pnp3322.lin_aux
#print axioms Found.Pnp3322.den_linGT
#print axioms Found.Pnp3322.den_linIT
#print axioms Found.Pnp3322.den_notIT
#print axioms Found.Pnp3322.den_linNT
#print axioms Found.Pnp3322.den_roundIT
#print axioms Found.Pnp3322.rprod_aux
#print axioms Found.Pnp3322.den_rprodT
#print axioms Found.Pnp3322.rprodL_congr
#print axioms Found.Pnp3322.prodR_eq
#print axioms Found.Pnp3322.andRS_eq
#print axioms Found.Pnp3322.den_prodRT
#print axioms Found.Pnp3322.den_orRST
#print axioms Found.Pnp3322.den_andRST
