/-
  T330 piece 3307. found/Pnp3307 -- chain 3, step C3-7 s4 (18t-11d): window 4's layer bounds bdOf E Gl (AccMajFinal)
  as a TL term. The Nat power p^j in the order of pp (ppT), the power a^e (powNT), the degree sum dE (dET), the degree
  bound Eb = max (t k) (max (dE k E) 1) (EbT, with maxNT of Pnp3046) and the norm bound BP = (8 n (k+1))^Eb (BPT) are TL terms with their
  meanings (den_ppT, den_powNT, den_dET, den_EbT, den_BPT); bdOfT runs over the coded layer list (glTy, Pnp3306) and
  puts (Eb, BP) of each layer, so its meaning is bdOf (den_bdOfT).
    * ppT, den_ppT, powNT, den_powNT, dET, den_dET, EbT, den_EbT, BPT, den_BPT, bdOfT, bd_aux,
      den_bdOfT.
  CIC dependence: none.
-/
import found.Pnp3306
import found.Pnp3048
import found.Pnp3046
import lib.acc.AccMajFinal
namespace Found.Pnp3307
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp2987 (Rn ren den_ren Agree nrec_congr lrec_congr)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3046 (maxNT den_maxNT)
open Found.Pnp3304 (wk3 agree_wk3)
open Found.Pnp3306 (glTy encGL wk2 agree_wk2)
open LibAccLayerC (LG)

variable {G : List Ty}

/-- p^j in the order of pp. -/
def ppT (p j : Tm G .nat) : Tm G .nat := .natrec j (.succ .zero) (mulT (ren p wk2) (.var .z))

theorem pp_nrec (p : Nat) : forall j : Nat, nrec (1 : Nat) (fun _ acc => Nat.mul p acc) j = LibAccLucasB.pp p j
  | 0 => rfl
  | j + 1 => congrArg (Nat.mul p) (pp_nrec p j)

theorem den_ppT (p j : Tm G .nat) (r : Env G) : den (ppT p j) r = LibAccLucasB.pp (den p r) (den j r) :=
  (nrec_congr (1 : Nat) _ (fun _ acc => Nat.mul (den p r) acc)
    (fun i acc => (den_mulT _ _ _).trans (congrArg (fun x => Nat.mul x acc)
      (den_ren p wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r acc i)))) (den j r)).trans (pp_nrec (den p r) (den j r))

/-- a^e. -/
def powNT (a e : Tm G .nat) : Tm G .nat := .natrec e (.succ .zero) (mulT (.var .z) (ren a wk2))

theorem pow_nrec (a : Nat) : forall e : Nat, nrec (1 : Nat) (fun _ acc => Nat.mul acc a) e = Nat.pow a e
  | 0 => rfl
  | e + 1 => congrArg (fun x => Nat.mul x a) (pow_nrec a e)

theorem den_powNT (a e : Tm G .nat) (r : Env G) : den (powNT a e) r = Nat.pow (den a r) (den e r) :=
  (nrec_congr (1 : Nat) _ (fun _ acc => Nat.mul acc (den a r))
    (fun i acc => (den_mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (ren a wk2) (Env.cons (t := .nat) acc (Env.cons (t := .nat) i r))).trans
      (congrArg (fun x => Nat.mul acc x)
      (den_ren a wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r acc i)))) (den e r)).trans (pow_nrec (den a r) (den e r))

/-- the degree sum dE k E. -/
def dET (k E : Tm G .nat) : Tm G .nat :=
  .natrec E .zero (addT (.var .z) (mulT (ren k wk2) (ppT (.succ (ren k wk2)) (.var (.s .z)))))

theorem dE_nrec (k : Nat) : forall E : Nat,
    nrec (0 : Nat) (fun i acc => Nat.add acc (Nat.mul k (LibAccLucasB.pp (Nat.succ k) i))) E = LibAccGateDeg.dE k E
  | 0 => rfl
  | E + 1 => congrArg (fun x => Nat.add x (Nat.mul k (LibAccLucasB.pp (Nat.succ k) E))) (dE_nrec k E)

theorem den_dET (k E : Tm G .nat) (r : Env G) : den (dET k E) r = LibAccGateDeg.dE (den k r) (den E r) := by
  have hs : forall (i acc : Nat), den (addT (.var .z) (mulT (ren k wk2) (ppT (.succ (ren k wk2)) (.var (.s .z)))))
      (Env.cons (t := .nat) acc (Env.cons (t := .nat) i r)) = Nat.add acc (Nat.mul (den k r) (LibAccLucasB.pp (Nat.succ (den k r)) i)) := by
    intro i acc
    have ek : den (ren k wk2) (Env.cons (t := .nat) acc (Env.cons (t := .nat) i r)) = den k r :=
      den_ren k wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r acc i)
    refine (den_add _ _ _).trans (congrArg (Nat.add acc) ((den_mulT _ _ _).trans ?_))
    refine congr (congrArg Nat.mul ek) ((den_ppT _ _ _).trans ?_)
    exact congrArg (fun x => LibAccLucasB.pp (Nat.succ x) i) ek
  exact (nrec_congr (0 : Nat) _ _ hs (den E r)).trans (dE_nrec (den k r) (den E r))

/-- the degree bound Eb k t E. -/
def EbT (k t E : Tm G .nat) : Tm G .nat := maxNT (mulT t k) (maxNT (dET k E) (.succ .zero))

theorem den_EbT (k t E : Tm G .nat) (r : Env G) :
    den (EbT k t E) r = LibAccLayerDeg.Eb (den k r) (den t r) (den E r) := by
  refine (den_maxNT _ _ _).trans ?_
  have e1 := den_mulT t k r
  have e2 : den (maxNT (dET k E) (.succ .zero)) r = LibAccPrimeList.maxN (LibAccGateDeg.dE (den k r) (den E r)) 1 :=
    (den_maxNT _ _ _).trans (congrArg (fun x => LibAccPrimeList.maxN x 1) (den_dET k E r))
  rw [e1, e2]
  rfl

def eightT : Tm G .nat := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

/-- the norm bound BP n k t E. -/
def BPT (n k t E : Tm G .nat) : Tm G .nat := powNT (mulT (mulT eightT n) (.succ k)) (EbT k t E)

theorem den_BPT (n k t E : Tm G .nat) (r : Env G) :
    den (BPT n k t E) r = LibAccLayerNormP.BP (den n r) (den k r) (den t r) (den E r) := by
  refine (den_powNT _ _ _).trans ?_
  have e1 : den (mulT (mulT eightT n) (.succ k)) r = Nat.mul (Nat.mul 8 (den n r)) (Nat.succ (den k r)) :=
    (den_mulT _ _ _).trans (congrArg (fun x => Nat.mul x (Nat.succ (den k r))) (den_mulT _ _ _))
  rw [e1, den_EbT]
  rfl

/-- **window 4's layer bounds as a TL term.** -/
def bdOfT (Gt : Tm G (.list glTy)) (E : Tm G .nat) : Tm G (.list (.prod .nat .nat)) :=
  .listrec Gt .nil
    (.cons (.pair (EbT (.fst (.snd (.var (.s .z)))) (.snd (.snd (.snd (.var (.s .z))))) (ren E wk3))
      (BPT (.fst (.snd (.snd (.var (.s .z))))) (.fst (.snd (.var (.s .z)))) (.snd (.snd (.snd (.var (.s .z))))) (ren E wk3)))
      (.var .z))

def stepB (E0 : Nat) (a : Ty.D glTy) (_ : List (Ty.D glTy)) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  (LibAccLayerDeg.Eb a.2.1 a.2.2.2 E0, LibAccLayerNormP.BP a.2.2.1 a.2.1 a.2.2.2 E0) :: acc

theorem bd_aux (E0 : Nat) : forall Gl : List (List LG × Nat × Nat × Nat),
    lrec ([] : List (Nat × Nat)) (stepB E0) (Gl.map encGL) = LibAccMajFinal.bdOf E0 Gl
  | [] => rfl
  | (_, _, _, _) :: Gl => congrArg (fun tl => _ :: tl) (bd_aux E0 Gl)

theorem pair_cons {x x' y y' : Nat} (h1 : x = x') (h2 : y = y') (acc : List (Nat × Nat)) :
    (x, y) :: acc = (x', y') :: acc := by
  subst h1; subst h2; rfl

theorem den_bdOfT (Gt : Tm G (.list glTy)) (E : Tm G .nat) (r : Env G)
    (Gl : List (List LG × Nat × Nat × Nat)) (hG : den Gt r = Gl.map encGL) :
    den (bdOfT Gt E) r = LibAccMajFinal.bdOf (den E r) Gl := by
  have hstep : forall (a : Ty.D glTy) (tl : Ty.D (.list glTy)) (acc : Ty.D (.list (.prod .nat .nat))),
      den (.cons (.pair (EbT (.fst (.snd (.var (.s .z)))) (.snd (.snd (.snd (.var (.s .z))))) (ren E wk3))
        (BPT (.fst (.snd (.snd (.var (.s .z))))) (.fst (.snd (.var (.s .z)))) (.snd (.snd (.snd (.var (.s .z))))) (ren E wk3)))
        (.var .z)) (Env.cons acc (Env.cons a (Env.cons tl r))) = stepB (den E r) a tl acc := by
    intro a tl acc
    have eE : den (ren E wk3) (Env.cons acc (Env.cons a (Env.cons tl r))) = den E r :=
      den_ren E wk3 r _ (agree_wk3 r acc a tl)
    have h1 := den_EbT (G := Ty.list (.prod .nat .nat) :: glTy :: Ty.list glTy :: G) (.fst (.snd (.var (.s .z))))
      (.snd (.snd (.snd (.var (.s .z))))) (ren E wk3) (Env.cons acc (Env.cons a (Env.cons tl r)))
    have h2 := den_BPT (G := Ty.list (.prod .nat .nat) :: glTy :: Ty.list glTy :: G) (.fst (.snd (.snd (.var (.s .z)))))
      (.fst (.snd (.var (.s .z)))) (.snd (.snd (.snd (.var (.s .z))))) (ren E wk3) (Env.cons acc (Env.cons a (Env.cons tl r)))
    exact pair_cons (h1.trans (congrArg (LibAccLayerDeg.Eb a.2.1 a.2.2.2) eE))
      (h2.trans (congrArg (LibAccLayerNormP.BP a.2.2.1 a.2.1 a.2.2.2) eE)) acc
  show lrec [] _ (den Gt r) = _
  refine (lrec_congr [] _ (stepB (den E r)) hstep (den Gt r)).trans ?_
  rw [hG]
  exact bd_aux (den E r) Gl

end Found.Pnp3307

#print axioms Found.Pnp3307.pp_nrec
#print axioms Found.Pnp3307.den_ppT
#print axioms Found.Pnp3307.pow_nrec
#print axioms Found.Pnp3307.den_powNT
#print axioms Found.Pnp3307.dE_nrec
#print axioms Found.Pnp3307.den_dET
#print axioms Found.Pnp3307.den_EbT
#print axioms Found.Pnp3307.den_BPT
#print axioms Found.Pnp3307.bd_aux
#print axioms Found.Pnp3307.pair_cons
#print axioms Found.Pnp3307.den_bdOfT
