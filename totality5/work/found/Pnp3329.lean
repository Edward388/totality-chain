/-
  T330 piece 3329. found/Pnp3329 -- chain 3, step C3-7 s4 (18t-11h-10): window 4's seed polynomials polsS as a TL term.
  layT Gl sigma pairs each layer (gs, k, n, t) of a circuit code with the next block of the seed list sigma; layTT
  builds it by a loop that appends one layer code per step (den_stepL, iter_lay, den_layTT; Pnp457.app_nil'). polsS Gl Bd w ss folds
  the variable x_w through the layers of every seed list of ss (Pnp3328.foldT); polsST is the TL map over ss
  (den_polsST), with the length of ss as N (Pnp3311.lenS_eq).
    * lsTy, stepL0, den_stepL, stepLT, iter_lay, layTT, den_layTT, sE, polsST, den_polsST.
  CIC dependence: none.
-/
import found.Pnp3328
import lib.acc.AccSumSym
import found.Pnp457
import found.Pnp3311
namespace Found.Pnp3329
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren wk1 agree_wk1 lift agree_lift nrec_congr)
open Found.Pnp2989 (hdT tlT lenT den_len appT den_app)
open Found.Pnp3304 (lgTy encLG wk3 agree_wk3)
open Found.Pnp3306 (glTy encGL)
open Found.Pnp3308 (dGL nrec_shift)
open Found.Pnp3313 (pTy decP varT den_varT)
open Found.Pnp3328 (layTy encLay foldT den_foldT)
open LibAccLayerC (LG)
open LibAccDepthSeed (Lay)
open LibAccFold2 (foldB2)
open LibAccTopMajC (GL layT)
open LibAccGoodMajor (hdS tlS)
open LibAccGateI (varI)

/-- the state: (layers of the circuit left, seed blocks left, layer codes so far). -/
def lsTy : Ty := .prod (.list glTy) (.prod (.list (.list (.list .nat))) (.list layTy))

variable {G : List Ty}

def stepL0 : Tm (lsTy :: G) lsTy :=
  .pair (tlT (.fst (.var .z)))
    (.pair (tlT (.fst (.snd (.var .z))))
      (appT (.snd (.snd (.var .z)))
        (.cons (.pair (.fst (hdT dGL (.fst (.var .z)))) (.pair (.fst (.snd (hdT dGL (.fst (.var .z))))) (hdT .nil (.fst (.snd (.var .z))))))
          .nil)))

theorem den_stepL (gs : List LG) (k n t : Nat) (Gl : GL) (σ : List (List (List Nat))) (acc : List (Ty.D layTy)) (r : Env G) :
    den (stepL0 (G := G)) (Env.cons (t := lsTy) (((gs, k, n, t) :: Gl).map encGL, (σ, acc)) r) =
      (Gl.map encGL, (tlS σ, acc ++ [encLay (gs, k, hdS σ)])) := by
  show (_, (_, den (appT (G := lsTy :: G) _ _) _)) = _
  rw [den_app]
  cases σ with
  | nil => rfl
  | cons _ _ => rfl

def stepLT : Tm (lsTy :: .nat :: G) lsTy := ren stepL0 (lift lsTy (wk1 .nat))

theorem iter_lay (r : Env G) : forall (Gl : GL) (σ : List (List (List Nat))) (acc : List (Ty.D layTy)),
    (nrec ((Gl.map encGL, (σ, acc)) : Ty.D lsTy) (fun _ y => den (stepL0 (G := G)) (Env.cons (t := lsTy) y r)) Gl.length).2.2 =
      acc ++ (layT Gl σ).map encLay
  | [], _, acc => (Found.Pnp457.app_nil' acc).symm
  | (gs, k, n, t) :: Gl, σ, acc => by
    refine (congrArg (fun y : Ty.D lsTy => y.2.2)
      (nrec_shift (fun y => den (stepL0 (G := G)) (Env.cons (t := lsTy) y r)) Gl.length _)).trans ?_
    refine (congrArg (fun y : Ty.D lsTy => (nrec y (fun _ y => den (stepL0 (G := G)) (Env.cons (t := lsTy) y r)) Gl.length).2.2)
      (den_stepL gs k n t Gl σ acc r)).trans ?_
    refine (iter_lay r Gl (tlS σ) (acc ++ [encLay (gs, k, hdS σ)])).trans ?_
    exact Found.Pnp2996.appG_assoc acc [encLay (gs, k, hdS σ)] ((layT Gl (tlS σ)).map encLay)

/-- **window 4's layer list of a circuit and a seed list, as a TL term.** -/
def layTT (Glt : Tm G (.list glTy)) (st : Tm G (.list (.list (.list .nat)))) : Tm G (.list layTy) :=
  .snd (.snd (.natrec (lenT Glt) (.pair Glt (.pair st .nil)) stepLT))

theorem den_layTT (Glt : Tm G (.list glTy)) (st : Tm G (.list (.list (.list .nat)))) (r : Env G) (Gl : GL)
    (h : den Glt r = Gl.map encGL) : den (layTT Glt st) r = (layT Gl (den st r)).map encLay := by
  have e := nrec_congr (A := Ty.D lsTy) ((den Glt r, (den st r, [])))
    (fun i x => den (stepLT (G := G)) (Env.cons (t := lsTy) x (Env.cons (t := .nat) i r)))
    (fun _ x => den (stepL0 (G := G)) (Env.cons (t := lsTy) x r))
    (fun i x => den_ren stepL0 _ _ _ (agree_lift lsTy (wk1 .nat) r _ (agree_wk1 .nat r i) x)) (den (lenT Glt) r)
  refine (congrArg (fun x : Ty.D lsTy => x.2.2) e).trans ?_
  rw [den_len, h, Found.Pnp3088.map_len encGL Gl]
  exact iter_lay r Gl (den st r) []

/-- the type of one seed list. -/
abbrev sE : Ty := .list (.list (.list .nat))

/-- **window 4's seed polynomials as a TL term.** -/
def polsST (Glt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (w : Tm G .nat) (sst : Tm G (.list sE)) :
    Tm G (.list pTy) :=
  .listrec sst .nil
    (.cons (foldT (layTT (ren Glt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.var (.s .z)))
        (ren Bt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.succ .zero)
        (ren (lenT sst) (wk3 (a := .list pTy) (b := sE) (c := .list sE)))
        (varT (ren w (wk3 (a := .list pTy) (b := sE) (c := .list sE)))))
      (.var .z))

theorem den_polsST (Glt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (w : Tm G .nat) (sst : Tm G (.list sE))
    (r : Env G) (Gl : GL) (h : den Glt r = Gl.map encGL) :
    LibAccFqRounds.mapL decP (den (polsST Glt Bt w sst) r) = LibAccSumSym.polsS Gl (den Bt r) (den w r) (den sst r) := by
  have aux : forall l : List (Ty.D sE),
      LibAccFqRounds.mapL decP (lrec [] (fun hd tl acc => den (G := .list pTy :: sE :: .list sE :: G)
        (foldT (layTT (ren Glt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.var (.s .z)))
          (ren Bt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.succ .zero)
          (ren (lenT sst) (wk3 (a := .list pTy) (b := sE) (c := .list sE)))
          (varT (ren w (wk3 (a := .list pTy) (b := sE) (c := .list sE)))))
        (Env.cons acc (Env.cons hd (Env.cons tl r))) :: acc) l) =
      LibAccFqRounds.mapL (fun σ => (foldB2 (layT Gl σ) (den Bt r) 1 (LibAccTopOne.lenS (den sst r)) (varI (den w r))).1) l := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      refine congr (congrArg List.cons ?_) ih
      have hG : den (ren Glt (wk3 (a := .list pTy) (b := sE) (c := .list sE)))
          (Env.cons (lrec [] (fun hd tl acc => den (G := .list pTy :: sE :: .list sE :: G)
            (foldT (layTT (ren Glt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.var (.s .z)))
              (ren Bt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.succ .zero)
              (ren (lenT sst) (wk3 (a := .list pTy) (b := sE) (c := .list sE)))
              (varT (ren w (wk3 (a := .list pTy) (b := sE) (c := .list sE)))))
            (Env.cons acc (Env.cons hd (Env.cons tl r))) :: acc) tl) (Env.cons hd (Env.cons tl r))) = Gl.map encGL :=
        (den_ren Glt _ r _ (agree_wk3 (a := .list pTy) (b := sE) (c := .list sE) r _ hd tl)).trans h
      refine (den_foldT _ _ _ _ _ _ (layT Gl hd) ((den_layTT _ (.var (.s .z)) _ Gl hG))).trans ?_
      have e1 := den_ren Bt (wk3 (a := .list pTy) (b := sE) (c := .list sE)) r _ (agree_wk3 (a := .list pTy) (b := sE) (c := .list sE) r
        (lrec [] (fun hd tl acc => den (G := .list pTy :: sE :: .list sE :: G)
          (foldT (layTT (ren Glt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.var (.s .z)))
            (ren Bt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.succ .zero)
            (ren (lenT sst) (wk3 (a := .list pTy) (b := sE) (c := .list sE)))
            (varT (ren w (wk3 (a := .list pTy) (b := sE) (c := .list sE)))))
          (Env.cons acc (Env.cons hd (Env.cons tl r))) :: acc) tl) hd tl)
      have e2 := (den_ren (lenT sst) (wk3 (a := .list pTy) (b := sE) (c := .list sE)) r _ (agree_wk3 (a := .list pTy) (b := sE) (c := .list sE) r
        (lrec [] (fun hd tl acc => den (G := .list pTy :: sE :: .list sE :: G)
          (foldT (layTT (ren Glt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.var (.s .z)))
            (ren Bt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.succ .zero)
            (ren (lenT sst) (wk3 (a := .list pTy) (b := sE) (c := .list sE)))
            (varT (ren w (wk3 (a := .list pTy) (b := sE) (c := .list sE)))))
          (Env.cons acc (Env.cons hd (Env.cons tl r))) :: acc) tl) hd tl)).trans
        ((den_len sst r).trans (Found.Pnp3311.lenS_eq (den sst r)).symm)
      have e3 := (den_varT (ren w (wk3 (a := .list pTy) (b := sE) (c := .list sE))) _).trans (congrArg varI (den_ren w
        (wk3 (a := .list pTy) (b := sE) (c := .list sE)) r _ (agree_wk3 (a := .list pTy) (b := sE) (c := .list sE) r
        (lrec [] (fun hd tl acc => den (G := .list pTy :: sE :: .list sE :: G)
          (foldT (layTT (ren Glt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.var (.s .z)))
            (ren Bt (wk3 (a := .list pTy) (b := sE) (c := .list sE))) (.succ .zero)
            (ren (lenT sst) (wk3 (a := .list pTy) (b := sE) (c := .list sE)))
            (varT (ren w (wk3 (a := .list pTy) (b := sE) (c := .list sE)))))
          (Env.cons acc (Env.cons hd (Env.cons tl r))) :: acc) tl) hd tl)))
      have e4 := congr (congr (congrArg (fun (B : List (Nat × Nat)) (N : Nat) (P : List (Int × List Nat)) => (foldB2 (layT Gl hd) B 1 N P).1) e1) e2) e3
      exact e4
  exact aux (den sst r)

end Found.Pnp3329

#print axioms Found.Pnp3329.den_stepL
#print axioms Found.Pnp3329.iter_lay
#print axioms Found.Pnp3329.den_layTT
#print axioms Found.Pnp3329.den_polsST
