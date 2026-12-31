/-
  T330 piece 3324. found/Pnp3324 -- chain 3, step C3-7 s4 (18t-11h-6): the MOD p^e gate polynomial as a TL term.
  With ppT of Pnp3307 (the power pp p j), factIT k ys i = 1 - (esymI ys (pp (k + 1) i))^k is window 4's factI
  (den_factIT, with esymIT of Pnp3323 and powIT of Pnp3319); prodET k ys e multiplies factI k ys i over i < e
  (den_prodET) and modPeIT k e ys = 1 - prodE k ys e is window 4's MOD p^e gate polynomial modPeI (den_modPeIT).
    * factIT, den_factIT, prodET, den_prodET, modPeIT, den_modPeIT.
  CIC dependence: none.
-/
import found.Pnp3323
import found.Pnp3307
namespace Found.Pnp3324
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3313 (pTy decP constT mulIT den_mulIT)
open Found.Pnp3319 (oneC powIT den_powIT)
open Found.Pnp3322 (notIT den_notIT)
open Found.Pnp3323 (esymIT den_esymIT)
open Found.Pnp3307 (ppT den_ppT)
open LibAccGateI (constI scI mulI powI esymI factI prodE modPeI notI)

variable {G : List Ty}

def factIT (k : Tm G .nat) (ys : Tm G (.list .nat)) (i : Tm G .nat) : Tm G pTy :=
  notIT (powIT (esymIT ys (ppT (.succ k) i)) k)

theorem den_factIT (k : Tm G .nat) (ys : Tm G (.list .nat)) (i : Tm G .nat) (r : Env G) :
    decP (den (factIT k ys i) r) = factI (den k r) (den ys r) (den i r) := by
  refine (den_notIT _ r).trans ?_
  refine congrArg notI ((den_powIT _ k r).trans ?_)
  refine congrArg (fun q => powI q (den k r)) ((den_esymIT ys _ r).trans ?_)
  exact congrArg (esymI (den ys r)) (den_ppT (.succ k) i r)

def prodET (k : Tm G .nat) (ys : Tm G (.list .nat)) (e : Tm G .nat) : Tm G pTy :=
  .natrec e (constT oneC) (mulIT (.var .z) (factIT (ren k (wk2 (a := pTy) (b := .nat))) (ren ys (wk2 (a := pTy) (b := .nat))) (.var (.s .z))))

theorem den_prodET (k : Tm G .nat) (ys : Tm G (.list .nat)) (e : Tm G .nat) (r : Env G) :
    decP (den (prodET k ys e) r) = prodE (den k r) (den ys r) (den e r) := by
  show decP (nrec (den (constT (G := G) oneC) r) (fun i acc => den (mulIT (.var .z) (factIT (ren k (wk2 (a := pTy) (b := .nat)))
    (ren ys (wk2 (a := pTy) (b := .nat))) (.var (.s .z)))) (Env.cons acc (Env.cons i r))) (den e r)) = _
  generalize den e r = n
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (den_mulIT (G := pTy :: .nat :: G) _ _ _).trans ?_
    refine congr (congrArg mulI ih) ((den_factIT (G := pTy :: .nat :: G) _ _ _ _).trans ?_)
    exact (congrArg (fun u => factI u (den (ren ys (wk2 (a := pTy) (b := .nat))) (Env.cons (t := pTy) (nrec _ _ n) (Env.cons (t := .nat) n r))) n)
      (den_ren k _ r _ (agree_wk2 (a := pTy) (b := .nat) r _ n))).trans
      (congrArg (fun u => factI (den k r) u n) (den_ren ys _ r _ (agree_wk2 (a := pTy) (b := .nat) r _ n)))

def modPeIT (k e : Tm G .nat) (ys : Tm G (.list .nat)) : Tm G pTy := notIT (prodET k ys e)

theorem den_modPeIT (k e : Tm G .nat) (ys : Tm G (.list .nat)) (r : Env G) :
    decP (den (modPeIT k e ys) r) = modPeI (den k r) (den e r) (den ys r) :=
  (den_notIT _ r).trans (congrArg notI (den_prodET k ys e r))

end Found.Pnp3324

#print axioms Found.Pnp3324.den_factIT
#print axioms Found.Pnp3324.den_prodET
#print axioms Found.Pnp3324.den_modPeIT
