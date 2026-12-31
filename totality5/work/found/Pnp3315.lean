/-
  T330 piece 3315. found/Pnp3315 -- chain 3, step C3-7 s4 (18t-11h-2): the SYM AND list of a polynomial as TL terms.
  On the pair encoding of Pnp3313, window 4's posL (each monomial repeated by the positive part of its coefficient),
  negL (repeated by the negative part), repK (K copies of a list), symL (positive part, then K copies of the negative
  part), sumP (the sum of a list of polynomials) and lastD (the innermost modulus) are TL terms: den_posT, den_negT,
  den_repKT, den_symLT, den_sumPT, den_lastDT. The repetition counts are the truncated differences a - b and b - a
  (Pnp3313.toNat_sNN, toNat_neg_sNN).
    * mTy, alTy, appL_eq, repT, den_repT, posT, den_posT, negT, den_negT, repKT, den_repKT, symLT, den_symLT, sumPT,
      den_sumPT, lastD_cons, lastDT, last_aux, den_lastDT.
  CIC dependence: none.
-/
import found.Pnp3313
import found.Pnp3306
import lib.acc.AccSumSym
namespace Found.Pnp3315
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (subT den_sub)
open Found.Pnp2987 (ren den_ren)
open Found.Pnp2989 (appT den_app)
open Found.Pnp3150 (bindGT den_bindGT)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3313 (cTy pTy dI decC decP decP_app toNat_sNN toNat_neg_sNN)
open LibAccFqRounds (mapL bindL)

/-- a monomial. -/
def mTy : Ty := .list .nat
/-- a list of AND gates. -/
def alTy : Ty := .list mTy

theorem appL_eq : forall (a b : List (List Nat)), LibAccPolAnd.appL a b = a ++ b
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons x) (appL_eq a b)

variable {G : List Ty}

/-- k copies of one monomial. -/
def repT (ms : Tm G mTy) (k : Tm G .nat) : Tm G alTy :=
  .natrec k .nil (.cons (ren ms (wk2 (a := alTy) (b := .nat))) (.var .z))

theorem den_repT (ms : Tm G mTy) (k : Tm G .nat) (r : Env G) :
    den (repT ms k) r = LibAccPolAnd.repL (den ms r) (den k r) := by
  show nrec [] (fun i acc => den (ren ms (wk2 (a := alTy) (b := .nat))) (Env.cons acc (Env.cons i r)) :: acc) (den k r) = _
  generalize den k r = n
  induction n with
  | zero => rfl
  | succ n ih =>
    show den (ren ms (wk2 (a := alTy) (b := .nat))) (Env.cons _ (Env.cons n r)) :: _ = den ms r :: LibAccPolAnd.repL (den ms r) n
    exact congr (congrArg List.cons (den_ren ms (wk2 (a := alTy) (b := .nat)) r _ (agree_wk2 (a := alTy) (b := .nat) r _ n))) ih

/-- window 4's positive AND list. -/
def posT (P : Tm G pTy) : Tm G alTy :=
  bindGT (repT (.snd (.var .z)) (subT (.fst (.fst (.var .z))) (.snd (.fst (.var .z))))) P

theorem pos_aux : forall l : List ((Nat × Nat) × List Nat),
    bindL (fun x => LibAccPolAnd.repL x.2 (x.1.1 - x.1.2)) l = LibAccPolAnd.posL (decP l)
  | [] => rfl
  | x :: l => by
    show LibAccPolAnd.repL x.2 (x.1.1 - x.1.2) ++ bindL _ l = LibAccPolAnd.appL (LibAccPolAnd.repL x.2 (dI x.1).toNat) _
    rw [appL_eq, pos_aux l]
    show _ = LibAccPolAnd.repL x.2 (Int.subNatNat x.1.1 x.1.2).toNat ++ _
    rw [toNat_sNN]
    rfl

theorem den_posT (P : Tm G pTy) (r : Env G) : den (posT P) r = LibAccPolAnd.posL (decP (den P r)) := by
  refine (den_bindGT _ P r).trans ?_
  refine Eq.trans ?_ (pos_aux (den P r))
  refine Found.Pnp3146.bind_congr _ _ (fun x => ?_) (den P r)
  refine (den_repT (G := cTy :: G) _ _ (Env.cons x r)).trans ?_
  exact congrArg (LibAccPolAnd.repL x.2) (den_sub (G := cTy :: G) _ _ (Env.cons x r))

/-- window 4's negative AND list. -/
def negT (P : Tm G pTy) : Tm G alTy :=
  bindGT (repT (.snd (.var .z)) (subT (.snd (.fst (.var .z))) (.fst (.fst (.var .z))))) P

theorem neg_aux : forall l : List ((Nat × Nat) × List Nat),
    bindL (fun x => LibAccPolAnd.repL x.2 (x.1.2 - x.1.1)) l = LibAccPolAnd.negL (decP l)
  | [] => rfl
  | x :: l => by
    show LibAccPolAnd.repL x.2 (x.1.2 - x.1.1) ++ bindL _ l = LibAccPolAnd.appL (LibAccPolAnd.repL x.2 (-(dI x.1)).toNat) _
    rw [appL_eq, neg_aux l]
    show _ = LibAccPolAnd.repL x.2 (-(Int.subNatNat x.1.1 x.1.2)).toNat ++ _
    rw [toNat_neg_sNN]
    rfl

theorem den_negT (P : Tm G pTy) (r : Env G) : den (negT P) r = LibAccPolAnd.negL (decP (den P r)) := by
  refine (den_bindGT _ P r).trans ?_
  refine Eq.trans ?_ (neg_aux (den P r))
  refine Found.Pnp3146.bind_congr _ _ (fun x => ?_) (den P r)
  refine (den_repT (G := cTy :: G) _ _ (Env.cons x r)).trans ?_
  exact congrArg (LibAccPolAnd.repL x.2) (den_sub (G := cTy :: G) _ _ (Env.cons x r))

/-- K copies of an AND list. -/
def repKT (l : Tm G alTy) (K : Tm G .nat) : Tm G alTy :=
  .natrec K .nil (appT (ren l (wk2 (a := alTy) (b := .nat))) (.var .z))

theorem den_repKT (l : Tm G alTy) (K : Tm G .nat) (r : Env G) :
    den (repKT l K) r = LibAccSymSeed.repK (den l r) (den K r) := by
  show nrec [] (fun i acc => den (appT (ren l (wk2 (a := alTy) (b := .nat))) (.var .z)) (Env.cons acc (Env.cons i r))) (den K r) = _
  generalize den K r = n
  induction n with
  | zero => rfl
  | succ n ih =>
    show den (appT (G := alTy :: .nat :: G) (ren l (wk2 (a := alTy) (b := .nat))) (.var .z)) (Env.cons _ (Env.cons n r)) =
      LibAccPolAnd.appL (den l r) (LibAccSymSeed.repK (den l r) n)
    refine (den_app (t := mTy) _ _ _).trans (Eq.trans ?_ (appL_eq _ _).symm)
    exact congr (congrArg List.append (den_ren l (wk2 (a := alTy) (b := .nat)) r _ (agree_wk2 (a := alTy) (b := .nat) r _ n))) ih

/-- window 4's SYM AND list of a polynomial. -/
def symLT (P : Tm G pTy) (K : Tm G .nat) : Tm G alTy := appT (posT P) (repKT (negT P) K)

theorem den_symLT (P : Tm G pTy) (K : Tm G .nat) (r : Env G) :
    den (symLT P K) r = LibAccSymSeed.symL (decP (den P r)) (den K r) := by
  refine (den_app (t := mTy) (posT P) (repKT (negT P) K) r).trans (Eq.trans ?_ (appL_eq _ _).symm)
  exact congr (congrArg List.append (den_posT P r))
    ((den_repKT (negT P) K r).trans (congrArg (fun z => LibAccSymSeed.repK z (den K r)) (den_negT P r)))

/-- the sum of a list of polynomials. -/
def sumPT (Ps : Tm G (.list pTy)) : Tm G pTy := bindGT (.var .z) Ps

theorem sum_aux : forall l : List (List ((Nat × Nat) × List Nat)),
    decP (bindL (fun x => x) l) = LibAccMajSum.sumP (mapL decP l)
  | [] => rfl
  | x :: l => by
    show decP (x ++ bindL _ l) = decP x ++ LibAccMajSum.sumP (mapL decP l)
    rw [decP_app, sum_aux l]

theorem den_sumPT (Ps : Tm G (.list pTy)) (r : Env G) :
    decP (den (sumPT Ps) r) = LibAccMajSum.sumP (mapL decP (den Ps r)) :=
  (congrArg decP (den_bindGT _ Ps r)).trans (sum_aux (den Ps r))

theorem lastD_cons (M x : Nat) : forall tl : List Nat,
    LibAccSymSeed.lastD M (x :: tl) = lcase x (fun _ _ => LibAccSymSeed.lastD M tl) tl
  | [] => rfl
  | _ :: _ => rfl

/-- the innermost modulus. -/
def lastDT (M : Tm G .nat) (Ms : Tm G (.list .nat)) : Tm G .nat :=
  .listrec Ms M (.listcase (.var (.s (.s .z))) (.var (.s .z)) (.var (.s (.s .z))))

theorem last_aux (m : Nat) : forall l : List Nat,
    lrec m (fun x tl acc => lcase x (fun _ _ => acc) tl) l = LibAccSymSeed.lastD m l
  | [] => rfl
  | x :: tl => by
    show lcase x (fun _ _ => lrec m (fun x tl acc => lcase x (fun _ _ => acc) tl) tl) tl = _
    rw [last_aux m tl, lastD_cons]

theorem den_lastDT (M : Tm G .nat) (Ms : Tm G (.list .nat)) (r : Env G) :
    den (lastDT M Ms) r = LibAccSymSeed.lastD (den M r) (den Ms r) :=
  last_aux (den M r) (den Ms r)

end Found.Pnp3315

#print axioms Found.Pnp3315.appL_eq
#print axioms Found.Pnp3315.den_repT
#print axioms Found.Pnp3315.pos_aux
#print axioms Found.Pnp3315.den_posT
#print axioms Found.Pnp3315.neg_aux
#print axioms Found.Pnp3315.den_negT
#print axioms Found.Pnp3315.den_repKT
#print axioms Found.Pnp3315.den_symLT
#print axioms Found.Pnp3315.sum_aux
#print axioms Found.Pnp3315.den_sumPT
#print axioms Found.Pnp3315.lastD_cons
#print axioms Found.Pnp3315.last_aux
#print axioms Found.Pnp3315.den_lastDT
