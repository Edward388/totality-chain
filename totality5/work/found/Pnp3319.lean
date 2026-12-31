/-
  T330 piece 3319. found/Pnp3319 -- chain 3, step C3-7 s4 (18t-11h-3): powers, amplification, products over a monomial
  and substitution of integer polynomials as TL terms. On the pair encoding of Pnp3313: powIT (powI), amp1T (amp1 =
  3 q^2 - 2 q^3), ampIT (j amplification steps, ampI), prodIT (the product of Q i over the variables of a monomial,
  prodI, with Q a TL term in the variable i) and substIT (substitution of Q i for each variable, substI) read back to
  window 4's operations: den_powIT, den_amp1T, den_ampIT, den_prodIT, den_substIT.
    * oneC, threeC, mtwoC, powIT, den_powIT, amp1T, den_amp1T, ampIT, den_ampIT, prodIT, prod_aux, den_prodIT, prodI_congr,
      substIT, subst_aux, den_substIT.
  CIC dependence: none.
-/
import found.Pnp3315
import lib.acc.AccFoldI
namespace Found.Pnp3319
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren wk1 agree_wk1 lift agree_lift)
open Found.Pnp2989 (appT)
open Found.Pnp3150 (bindGT den_bindGT rh agree_rh)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3313 (cpTy cTy pTy dI decC decP decP_app constT scT den_scT mulIT den_mulIT den_appP)
open LibAccFqRounds (mapL bindL)
open LibAccGateI (constI scI mulI powI)

variable {G : List Ty}

def oneC : Tm G cpTy := .pair (.succ .zero) .zero
def threeC : Tm G cpTy := .pair (.succ (.succ (.succ .zero))) .zero
def mtwoC : Tm G cpTy := .pair .zero (.succ (.succ .zero))

/-- the d-th power. -/
def powIT (P : Tm G pTy) (d : Tm G .nat) : Tm G pTy :=
  .natrec d (constT oneC) (mulIT (.var .z) (ren P (wk2 (a := pTy) (b := .nat))))

theorem den_powIT (P : Tm G pTy) (d : Tm G .nat) (r : Env G) :
    decP (den (powIT P d) r) = powI (decP (den P r)) (den d r) := by
  show decP (nrec (den (constT (G := G) oneC) r)
    (fun i acc => den (mulIT (.var .z) (ren P (wk2 (a := pTy) (b := .nat)))) (Env.cons acc (Env.cons i r))) (den d r)) = _
  generalize den d r = n
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (den_mulIT (G := pTy :: .nat :: G) (.var .z) (ren P (wk2 (a := pTy) (b := .nat))) _).trans ?_
    show mulI (decP (nrec _ _ n)) (decP (den (ren P (wk2 (a := pTy) (b := .nat))) (Env.cons _ (Env.cons n r)))) =
      mulI (powI (decP (den P r)) n) (decP (den P r))
    rw [ih]
    exact congrArg (fun z => mulI (powI (decP (den P r)) n) (decP z))
      (den_ren P (wk2 (a := pTy) (b := .nat)) r _ (agree_wk2 (a := pTy) (b := .nat) r _ n))

/-- one amplification step 3 q^2 - 2 q^3. -/
def amp1T (q : Tm G pTy) : Tm G pTy :=
  appT (t := cTy) (scT threeC (mulIT q q)) (scT mtwoC (mulIT (mulIT q q) q))

theorem den_amp1T (q : Tm G pTy) (r : Env G) : decP (den (amp1T q) r) = LibAccFoldI.amp1 (decP (den q r)) := by
  refine (den_appP _ _ r).trans ?_
  rw [den_scT, den_scT, den_mulIT, den_mulIT, den_mulIT]
  rfl

/-- j amplification steps. -/
def ampIT (j : Tm G .nat) (q : Tm G pTy) : Tm G pTy :=
  .natrec j q (amp1T (.var .z))

theorem den_ampIT (j : Tm G .nat) (q : Tm G pTy) (r : Env G) :
    decP (den (ampIT j q) r) = LibAccFoldI.ampI (den j r) (decP (den q r)) := by
  show decP (nrec (den q r) (fun i acc => den (amp1T (G := pTy :: .nat :: G) (.var .z)) (Env.cons acc (Env.cons i r))) (den j r)) = _
  generalize den j r = n
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (den_amp1T (G := pTy :: .nat :: G) (.var .z) _).trans ?_
    show LibAccFoldI.amp1 (decP (nrec _ _ n)) = LibAccFoldI.amp1 (LibAccFoldI.ampI n (decP (den q r)))
    rw [ih]

/-- the product of Q i over the variables i of a monomial; Q is a term in the variable i. -/
def prodIT (Q : Tm (.nat :: G) pTy) (ms : Tm G (.list .nat)) : Tm G pTy :=
  .listrec ms (constT oneC) (mulIT (ren Q (rh (a := .nat) (b := pTy))) (.var .z))

theorem prod_aux (Q : Tm (.nat :: G) pTy) (r : Env G) : forall ms : List Nat,
    decP (lrec (den (constT (G := G) oneC) r)
      (fun x tl acc => den (mulIT (ren Q (rh (a := .nat) (b := pTy))) (.var .z)) (Env.cons acc (Env.cons x (Env.cons tl r)))) ms) =
      LibAccSubstI.prodI (fun i => decP (den Q (Env.cons i r))) ms
  | [] => rfl
  | x :: ms => by
    refine (den_mulIT (G := pTy :: .nat :: .list .nat :: G) (ren Q (rh (a := .nat) (b := pTy))) (.var .z) _).trans ?_
    show mulI (decP (den (ren Q (rh (a := .nat) (b := pTy))) (Env.cons _ (Env.cons x (Env.cons ms r))))) (decP (lrec _ _ ms)) =
      mulI (decP (den Q (Env.cons x r))) (LibAccSubstI.prodI (fun i => decP (den Q (Env.cons i r))) ms)
    exact congr (congrArg mulI (congrArg decP (den_ren Q (rh (a := .nat) (b := pTy)) (Env.cons x r) _
      (agree_rh (G := G) (a := .nat) (b := pTy) r x _ ms)))) (prod_aux Q r ms)

theorem den_prodIT (Q : Tm (.nat :: G) pTy) (ms : Tm G (.list .nat)) (r : Env G) :
    decP (den (prodIT Q ms) r) = LibAccSubstI.prodI (fun i => decP (den Q (Env.cons i r))) (den ms r) :=
  prod_aux Q r (den ms r)

theorem prodI_congr (Qf Qg : Nat -> List (Int × List Nat)) (h : forall i, Qf i = Qg i) :
    forall ms : List Nat, LibAccSubstI.prodI Qf ms = LibAccSubstI.prodI Qg ms
  | [] => rfl
  | i :: ms => by
    show mulI (Qf i) (LibAccSubstI.prodI Qf ms) = mulI (Qg i) (LibAccSubstI.prodI Qg ms)
    rw [h i, prodI_congr Qf Qg h ms]

/-- substitution of Q i for each variable i. -/
def substIT (Q : Tm (.nat :: G) pTy) (P : Tm G pTy) : Tm G pTy :=
  bindGT (scT (.fst (.var .z)) (prodIT (ren Q (lift .nat (wk1 cTy))) (.snd (.var .z)))) P

theorem subst_aux (g : (Nat × Nat) × List Nat -> List ((Nat × Nat) × List Nat)) (Qf : Nat -> List (Int × List Nat))
    (hg : forall x, decP (g x) = scI (dI x.1) (LibAccSubstI.prodI Qf x.2)) :
    forall l, decP (bindL g l) = LibAccSubstI.substI Qf (decP l)
  | [] => rfl
  | x :: l => by
    show decP (g x ++ bindL g l) = scI (dI x.1) (LibAccSubstI.prodI Qf x.2) ++ LibAccSubstI.substI Qf (decP l)
    rw [decP_app, hg x, subst_aux g Qf hg l]

theorem den_substIT (Q : Tm (.nat :: G) pTy) (P : Tm G pTy) (r : Env G) :
    decP (den (substIT Q P) r) = LibAccSubstI.substI (fun i => decP (den Q (Env.cons i r))) (decP (den P r)) := by
  refine (congrArg decP (den_bindGT _ P r)).trans ?_
  refine subst_aux _ _ (fun x => ?_) (den P r)
  refine (den_scT (G := cTy :: G) (.fst (.var .z)) _ (Env.cons x r)).trans ?_
  refine congrArg (scI (dI x.1)) ((den_prodIT (G := cTy :: G) _ (.snd (.var .z)) (Env.cons x r)).trans ?_)
  exact prodI_congr _ _ (fun i => congrArg decP (den_ren Q (lift .nat (wk1 cTy)) (Env.cons i r) _
    (agree_lift .nat (wk1 cTy) r (Env.cons x r) (agree_wk1 cTy r x) i))) x.2

end Found.Pnp3319

#print axioms Found.Pnp3319.den_powIT
#print axioms Found.Pnp3319.den_amp1T
#print axioms Found.Pnp3319.den_ampIT
#print axioms Found.Pnp3319.prod_aux
#print axioms Found.Pnp3319.den_prodIT
#print axioms Found.Pnp3319.prodI_congr
#print axioms Found.Pnp3319.subst_aux
#print axioms Found.Pnp3319.den_substIT
