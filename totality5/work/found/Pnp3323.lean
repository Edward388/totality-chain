/-
  T330 piece 3323. found/Pnp3323 -- chain 3, step C3-7 s4 (18t-11h-5): elementary symmetric polynomials as a TL term.
  Window 4's esymI ys k recurses on ys and k together. Its values for k = 0, ..., K form the vector esV ys K =
  [esymI ys 0, ..., esymI ys K]; the vector for y :: ys is 1 followed by the pairs v_(k+1) + y v_k of the vector for ys
  (esV_cons, with pairUpL; pair_range), and the vector for [] is 1 followed by K empty polynomials (esV_nil). esVT
  computes the vector by a fold over ys (den_esVT, with pairUpT and den_pairUpT), and esymIT ys k reads entry k of
  esVT ys k (Pnp3310.nthGT, nth_range), so it reads back to esymI ys k (den_esymIT).
    * dropG, nrec_dropG, den_nthGD (nthGT of Pnp3310 read through dropG), pairUpL, wk5, pairUpT, pair_aux, den_pairUpT, esV, pair_range, esV_cons, rep_nil, baseT, esV_nil, esVT, esv_aux,
      den_esVT, decP_nth, nth_range, esymIT, den_esymIT.
  CIC dependence: none.
-/
import found.Pnp3322
import found.Pnp3310
import lib.acc.AccGatePolL
namespace Found.Pnp3323
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren Rn Agree)
open Found.Pnp2989 (appT)
open Found.Pnp3313 (cpTy cTy pTy decP constT varT den_varT mulIT den_mulIT den_appP)
open Found.Pnp3319 (oneC)
open LibAccFqRounds (mapL)
open LibAccGateI (constI varI scI mulI esymI)
open LibAccGatePolL (rangeFrom)
open Found.Pnp3310 (nthGT)

def dropG {A : Type} : Nat -> List A -> List A
  | 0, a => a
  | k + 1, a => dropG k (lcase [] (fun _ t => t) a)

variable {G : List Ty}

theorem nrec_dropG {A : Type} (a : List A) : forall i : Nat,
    nrec a (fun _ acc => lcase [] (fun _ t => t) acc) i = dropG i a
  | 0 => rfl
  | i + 1 => by
    show lcase [] (fun _ t => t) (nrec a (fun _ acc => lcase [] (fun _ t => t) acc) i) = dropG (i + 1) a
    rw [nrec_dropG a i]
    exact (drop_tl i a).symm
where
  drop_tl : forall (i : Nat) (a : List A), dropG (i + 1) a = lcase [] (fun _ t => t) (dropG i a)
    | 0, _ => rfl
    | i + 1, a => drop_tl i (lcase [] (fun _ t => t) a)

theorem den_nthGD {t : Ty} (d : Tm G t) (a : Tm G (.list t)) (i : Tm G .nat) (r : Env G) :
    den (nthGT d a i) r = lcase (den d r) (fun x _ => x) (dropG (den i r) (den a r)) :=
  congrArg (lcase (den d r) (fun x _ => x)) (nrec_dropG (den a r) (den i r))

/-- the pairs v_(k+1) + y v_k of consecutive entries. -/
def pairUpL (y : Nat) : List (List (Int × List Nat)) -> List (List (Int × List Nat))
  | [] => []
  | [_] => []
  | a :: b :: rest => (b ++ mulI (varI y) a) :: pairUpL y (b :: rest)

def wk5 {a b c d e : Ty} : Rn G (a :: b :: c :: d :: e :: G) := fun v => .s (.s (.s (.s (.s v))))

def pairUpT (y : Tm G .nat) (v : Tm G (.list pTy)) : Tm G (.list pTy) :=
  .listrec v .nil (.listcase (.var (.s (.s .z))) .nil
    (.cons (appT (t := cTy) (.var .z) (mulIT (varT (ren y (wk5 (a := pTy) (b := .list pTy) (c := .list pTy) (d := pTy) (e := .list pTy))))
      (.var (.s (.s (.s .z)))))) (.var (.s (.s .z)))))

theorem pair_aux (y : Tm G .nat) (r : Env G) : forall l : List (List ((Nat × Nat) × List Nat)),
    mapL decP (lrec [] (fun x tl acc => den (G := .list pTy :: pTy :: .list pTy :: G) (.listcase (.var (.s (.s .z))) .nil
      (.cons (appT (t := cTy) (.var .z) (mulIT (varT (ren y (wk5 (a := pTy) (b := .list pTy) (c := .list pTy) (d := pTy) (e := .list pTy))))
        (.var (.s (.s (.s .z)))))) (.var (.s (.s .z))))) (Env.cons acc (Env.cons x (Env.cons tl r)))) l) =
      pairUpL (den y r) (mapL decP l)
  | [] => rfl
  | [_] => rfl
  | x :: h :: t => by
    have hy : forall (e1 : Ty.D pTy) (e2 e3 : Ty.D (.list pTy)) (e4 : Ty.D pTy) (e5 : Ty.D (.list pTy)),
        den (ren y (wk5 (a := pTy) (b := .list pTy) (c := .list pTy) (d := pTy) (e := .list pTy)))
          (Env.cons e1 (Env.cons e2 (Env.cons e3 (Env.cons e4 (Env.cons e5 r))))) = den y r :=
      fun _ _ _ _ _ => den_ren y _ r _ (fun _ _ => rfl)
    refine congr (congrArg List.cons ?_) (pair_aux y r (h :: t))
    refine (den_appP (G := pTy :: .list pTy :: .list pTy :: pTy :: .list pTy :: G) _ _ _).trans ?_
    refine congrArg (decP h ++ ·) ((den_mulIT (G := pTy :: .list pTy :: .list pTy :: pTy :: .list pTy :: G) _ _ _).trans ?_)
    exact congrArg (fun u => mulI (varI u) (decP x)) (hy _ _ _ _ _)

theorem den_pairUpT (y : Tm G .nat) (v : Tm G (.list pTy)) (r : Env G) :
    mapL decP (den (pairUpT y v) r) = pairUpL (den y r) (mapL decP (den v r)) :=
  pair_aux y r (den v r)

/-- the vector [esymI ys 0, ..., esymI ys K]. -/
def esV (ys : List Nat) (K : Nat) : List (List (Int × List Nat)) := mapL (esymI ys) (rangeFrom 0 (K + 1))

theorem pair_range (y : Nat) (ys : List Nat) : forall (c j : Nat),
    mapL (esymI (y :: ys)) (rangeFrom (j + 1) c) = pairUpL y (mapL (esymI ys) (rangeFrom j (c + 1)))
  | 0, _ => rfl
  | c + 1, j => congrArg ((esymI ys (j + 1) ++ mulI (varI y) (esymI ys j)) :: ·) (pair_range y ys c (j + 1))

theorem esV_cons (y : Nat) (ys : List Nat) (K : Nat) : esV (y :: ys) K = constI 1 :: pairUpL y (esV ys K) :=
  congrArg (constI 1 :: ·) (pair_range y ys K 0)

theorem rep_nil : forall (K j : Nat), mapL (esymI []) (rangeFrom (j + 1) K) =
    mapL decP (nrec [] (fun _ acc => ([] : List ((Nat × Nat) × List Nat)) :: acc) K)
  | 0, _ => rfl
  | K + 1, j => congrArg (([] : List (Int × List Nat)) :: ·) (rep_nil K (j + 1))

def baseT (K : Tm G .nat) : Tm G (.list pTy) := .cons (constT oneC) (.natrec K .nil (.cons .nil (.var .z)))

theorem esV_nil (K : Tm G .nat) (r : Env G) : mapL decP (den (baseT K) r) = esV [] (den K r) :=
  congrArg (constI 1 :: ·) (rep_nil (den K r) 0).symm

/-- the vector of elementary symmetric polynomials as a fold over the variables. -/
def esVT (ys : Tm G (.list .nat)) (K : Tm G .nat) : Tm G (.list pTy) :=
  .listrec ys (baseT K) (.cons (constT oneC) (pairUpT (.var (.s .z)) (.var .z)))

theorem esv_aux (ys : Tm G (.list .nat)) (K : Tm G .nat) (r : Env G) : forall l : List Nat,
    mapL decP (lrec (den (baseT K) r) (fun y tl acc => den (G := .list pTy :: .nat :: .list .nat :: G)
      (.cons (constT oneC) (pairUpT (.var (.s .z)) (.var .z))) (Env.cons acc (Env.cons y (Env.cons tl r)))) l) = esV l (den K r)
  | [] => esV_nil K r
  | y :: l => by
    refine (congrArg (constI 1 :: ·) (den_pairUpT (G := .list pTy :: .nat :: .list .nat :: G) (.var (.s .z)) (.var .z) _)).trans ?_
    refine Eq.trans ?_ (esV_cons y l (den K r)).symm
    exact congrArg (fun v => constI 1 :: pairUpL y v) (esv_aux ys K r l)

theorem den_esVT (ys : Tm G (.list .nat)) (K : Tm G .nat) (r : Env G) :
    mapL decP (den (esVT ys K) r) = esV (den ys r) (den K r) :=
  esv_aux ys K r (den ys r)

theorem decP_nth : forall (k : Nat) (l : List (List ((Nat × Nat) × List Nat))),
    decP (lcase [] (fun x _ => x) (dropG k l)) = lcase [] (fun x _ => x) (dropG k (mapL decP l))
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | k + 1, [] => decP_nth k []
  | k + 1, _ :: l => decP_nth k l

theorem nth_range (f : Nat -> List (Int × List Nat)) : forall (K j : Nat),
    lcase [] (fun x _ => x) (dropG K (mapL f (rangeFrom j (K + 1)))) = f (j + K)
  | 0, _ => rfl
  | K + 1, j => by
    show lcase [] (fun x _ => x) (dropG K (mapL f (rangeFrom (j + 1) (K + 1)))) = f (j + (K + 1))
    rw [nth_range f K (j + 1), Nat.succ_add]
    rfl

/-- esymI ys k as a TL term. -/
def esymIT (ys : Tm G (.list .nat)) (k : Tm G .nat) : Tm G pTy := nthGT .nil (esVT ys k) k

theorem den_esymIT (ys : Tm G (.list .nat)) (k : Tm G .nat) (r : Env G) :
    decP (den (esymIT ys k) r) = esymI (den ys r) (den k r) := by
  refine (congrArg decP (den_nthGD .nil (esVT ys k) k r)).trans ?_
  refine (decP_nth (den k r) (den (esVT ys k) r)).trans ?_
  rw [den_esVT]
  exact (nth_range (esymI (den ys r)) (den k r) 0).trans (congrArg (esymI (den ys r)) (Nat.zero_add _))

end Found.Pnp3323

#print axioms Found.Pnp3323.nrec_dropG
#print axioms Found.Pnp3323.den_nthGD
#print axioms Found.Pnp3323.pair_aux
#print axioms Found.Pnp3323.den_pairUpT
#print axioms Found.Pnp3323.pair_range
#print axioms Found.Pnp3323.esV_cons
#print axioms Found.Pnp3323.rep_nil
#print axioms Found.Pnp3323.esV_nil
#print axioms Found.Pnp3323.esv_aux
#print axioms Found.Pnp3323.den_esVT
#print axioms Found.Pnp3323.decP_nth
#print axioms Found.Pnp3323.nth_range
#print axioms Found.Pnp3323.den_esymIT
