/-
  T330 piece 3336. found/Pnp3336 -- chain 3, step C3-7 s4 (18t-11h-14): the relative slot compiler compRF as a fold
  over the formula code.
  The fold value of a formula is crTy = (slots, (wires, depth)): the relative slots of compRF f coded by encSR, the
  one-element list of its output wire, and dpA f; for a list of formulas the wires of compRL and dpL (encC). The
  algebra crOps R psL tab (Ops of Pnp3025) builds them: a variable gives no slot; a negation negates the wire
  (negWT); an AND or OR gate adds one main slot at time (R + 1)(d + 1) (gateT, den_gateT); a MOD m gate adds the
  piece slots of the certificate read from the table tab (piecesRT, pwiresRT, den_modT); a cons moves the slots and
  wires of the tail by the slot count of the head (shST, shWT, den_consT). Every value is the one of Pnp3332
  (sem_crA, sem_crL) when tab holds the certificate fac m of every MOD gate of the formula.
    * crTy, encC, mapL_len, npl, slotT, gateT, den_slotT, den_gateT, ksT, slotM, modT, den_modT, shS_list, shW_list,
      consT, den_consT, crOps, sem_crA, sem_crL.
  CIC dependence: none.
-/
import found.Pnp3334
import found.Pnp3042
import found.Pnp3025
import found.Pnp3146
namespace Found.Pnp3336
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren wk1 agree_wk1 den_wk1)
open Found.Pnp2986 (addT den_add)
open Found.Pnp2989 (appT den_app lenT den_len)
open Found.Pnp3042 (maxT den_maxT)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3150 (mapGT den_mapGT)
open Found.Pnp3310 (nthG nthGT den_nthGT)
open Found.Pnp3304 (gkTy encGK)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3025 (Ops alOf)
open Found.Pnp3023 (semA semL)
open Found.Pnp815 (AF AFL dpA dpL)
open Found.Pnp3332 (WR SR shW shS piecesR pwiresR compRF compRL)
open Found.Pnp3334 (wrTy srTy encSR idxT shWT den_shWT shST den_shST negWT den_negWT pwiresRT den_pwiresRT piecesRT den_piecesRT)
open LibAccFqRounds (mapL)
open LibAccLayerC (GK)
open LibAccToLC (tMain nPieces)
open LibAccPrimeList (ModsOK ModsOKL)

abbrev crTy : Ty := .prod (.list srTy) (.prod (.list wrTy) .nat)

def encC (S : List SR) (W : List WR) (d : Nat) : Ty.D crTy := (mapL encSR S, (W, d))

theorem mapL_len {A B : Type} (f : A -> B) : forall l : List A, (mapL f l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (mapL_len f l)

theorem npl : forall l : List (Nat × Nat), nPieces l = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (npl l)

variable {G : List Ty}

/-- the main slot of an AND (k = 0) or OR (k = 1) gate. -/
def slotT (R : Tm G .nat) (k : Nat) : Tm (crTy :: G) srTy :=
  .pair (mulT (.succ (ren R (wk1 crTy))) (.succ (.snd (.snd (.var .z))))) (.pair (.pair (numT k) (.pair .zero .zero)) (.fst (.snd (.var .z))))

/-- an AND (k = 0) or OR (k = 1) gate over the list value. -/
def gateT (R : Tm G .nat) (k : Nat) : Tm (crTy :: G) crTy :=
  .pair (appT (.fst (.var .z)) (.cons (slotT R k) .nil))
    (.pair (.cons (.pair (.pair (lenT (.fst (.var .z))) .ff) .tt) .nil) (.succ (.snd (.snd (.var .z)))))

theorem den_slotT (R : Tm G .nat) (k : Nat) (g : GK) (hg : encGK g = (k, ((0 : Nat), (0 : Nat)))) (r : Env G)
    (S : List SR) (W : List WR) (d : Nat) :
    den (slotT R k) (Env.cons (encC S W d) r) = encSR (tMain (den R r) (d + 1), (g, W)) := by
  show ((den (mulT (.succ (ren R (wk1 crTy))) (.succ (.snd (.snd (.var .z))))) (Env.cons (encC S W d) r),
    ((den (numT (H := crTy :: G) k) (Env.cons (encC S W d) r), ((0 : Nat), (0 : Nat))), W)) : Ty.D srTy) =
    ((Nat.mul (Nat.succ (den R r)) (Nat.succ d), (encGK g, W)) : Ty.D srTy)
  rw [den_mulT, den_numT, hg]
  show ((Nat.mul (Nat.succ (den (ren R (wk1 crTy)) (Env.cons (encC S W d) r))) (Nat.succ d), _) : Ty.D srTy) = _
  rw [den_wk1]
  rfl

theorem den_gateT (R : Tm G .nat) (k : Nat) (g : GK) (hg : encGK g = (k, ((0 : Nat), (0 : Nat)))) (r : Env G)
    (S : List SR) (W : List WR) (d : Nat) :
    den (gateT R k) (Env.cons (encC S W d) r) =
      encC (S ++ [(tMain (den R r) (d + 1), (g, W))]) [((S.length, false), true)] (d + 1) := by
  have eL : den (appT (.fst (.var .z)) (.cons (slotT R k) .nil)) (Env.cons (encC S W d) r) =
      mapL encSR (S ++ [(tMain (den R r) (d + 1), (g, W))]) :=
    (den_app _ _ _).trans ((congrArg (List.append (mapL encSR S)) (congrArg (fun a => [a]) (den_slotT R k g hg r S W d))).trans
      (Found.Pnp3146.map_app encSR S [(tMain (den R r) (d + 1), (g, W))]).symm)
  have eN : den (lenT (G := crTy :: G) (.fst (.var .z))) (Env.cons (encC S W d) r) = S.length :=
    (den_len _ _).trans (mapL_len encSR S)
  exact congr (congrArg Prod.mk eL) (congrArg (fun a => (([((a, false), true)] : List WR), Nat.succ d)) eN)

/-- the certificate of the MOD gate read from the table. -/
def ksT (tab : Tm G (.list (.list (.prod .nat .nat)))) : Tm (crTy :: .nat :: G) (.list (.prod .nat .nat)) :=
  nthGT .nil (ren tab (wk2 (a := crTy) (b := .nat))) (.var (.s .z))

/-- the main slot of a MOD gate. -/
def slotM (R : Tm G .nat) (tab : Tm G (.list (.list (.prod .nat .nat)))) : Tm (crTy :: .nat :: G) srTy :=
  .pair (mulT (.succ (ren R (wk2 (a := crTy) (b := .nat)))) (.succ (.snd (.snd (.var .z)))))
    (.pair (.pair (numT 1) (.pair .zero .zero)) (pwiresRT (lenT (.fst (.var .z))) (lenT (ksT tab))))

/-- a MOD gate over the list value. -/
def modT (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) : Tm (crTy :: .nat :: G) crTy :=
  .pair (appT (.fst (.var .z)) (appT (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z))))
      (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (.cons (slotM R tab) .nil)))
    (.pair (.cons (.pair (.pair (addT (lenT (.fst (.var .z))) (lenT (ksT tab))) .ff) .tt) .nil) (.succ (.snd (.snd (.var .z)))))

theorem den_modT (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G)
    (m : Ty.D .nat) (S : List SR) (W : List WR) (d : Nat) :
    den (modT R psL tab) (Env.cons (encC S W d) (Env.cons m r)) =
      encC (S ++ (piecesR (den R r) (den psL r) (d + 1) W (nthG [] (den tab r) m) ++
        [(tMain (den R r) (d + 1), (GK.orK, pwiresR S.length (nPieces (nthG [] (den tab r) m))))]))
        [((S.length + nPieces (nthG [] (den tab r) m), false), true)] (d + 1) := by
  have eR : den (ren R (wk2 (a := crTy) (b := .nat))) (Env.cons (encC S W d) (Env.cons m r)) = den R r :=
    den_ren R _ r _ (agree_wk2 (a := crTy) (b := .nat) r _ m)
  have eP : den (ren psL (wk2 (a := crTy) (b := .nat))) (Env.cons (encC S W d) (Env.cons m r)) = den psL r :=
    den_ren psL _ r _ (agree_wk2 (a := crTy) (b := .nat) r _ m)
  have eK : den (ksT tab) (Env.cons (encC S W d) (Env.cons m r)) = nthG [] (den tab r) m :=
    congrArg (fun t => nthG [] t m) (den_ren tab _ r _ (agree_wk2 (a := crTy) (b := .nat) r _ m))
  have eS : den (lenT (G := crTy :: .nat :: G) (.fst (.var .z))) (Env.cons (encC S W d) (Env.cons m r)) = S.length :=
    (den_len _ _).trans (mapL_len encSR S)
  have eKl : den (lenT (ksT tab)) (Env.cons (encC S W d) (Env.cons m r)) = nPieces (nthG [] (den tab r) m) :=
    (den_len _ _).trans ((congrArg List.length eK).trans (npl _).symm)
  have e3 : ((den (ren R (wk2 (a := crTy) (b := .nat))) (Env.cons (encC S W d) (Env.cons m r)),
      (den (ren psL (wk2 (a := crTy) (b := .nat))) (Env.cons (encC S W d) (Env.cons m r)),
        den (ksT tab) (Env.cons (encC S W d) (Env.cons m r)))) : Nat × (List Nat × List (Nat × Nat))) =
      (den R r, (den psL r, nthG [] (den tab r) m)) := by
    rw [eR, eP, eK]
    rfl
  have ePc : den (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z))))
      (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (Env.cons (encC S W d) (Env.cons m r)) =
      mapL encSR (piecesR (den R r) (den psL r) (d + 1) W (nthG [] (den tab r) m)) :=
    (den_piecesRT _ _ _ _ _ _).trans (congrArg (fun p : Nat × (List Nat × List (Nat × Nat)) =>
      mapL encSR (piecesR p.1 p.2.1 (d + 1) W p.2.2)) e3)
  have eSl : den (slotM R tab) (Env.cons (encC S W d) (Env.cons m r)) =
      encSR (tMain (den R r) (d + 1), (GK.orK, pwiresR S.length (nPieces (nthG [] (den tab r) m)))) := by
    show ((den (mulT (.succ (ren R (wk2 (a := crTy) (b := .nat)))) (.succ (.snd (.snd (.var .z))))) (Env.cons (encC S W d) (Env.cons m r)),
      ((den (numT (H := crTy :: .nat :: G) 1) (Env.cons (encC S W d) (Env.cons m r)), ((0 : Nat), (0 : Nat))),
        den (pwiresRT (lenT (.fst (.var .z))) (lenT (ksT tab))) (Env.cons (encC S W d) (Env.cons m r)))) : Ty.D srTy) = _
    rw [den_mulT, den_pwiresRT, eS, eKl]
    show ((Nat.mul (Nat.succ (den (ren R (wk2 (a := crTy) (b := .nat))) (Env.cons (encC S W d) (Env.cons m r)))) (Nat.succ d), _) : Ty.D srTy) = _
    rw [eR]
    rfl
  have eL : den (appT (.fst (.var .z)) (appT (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z))))
      (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (.cons (slotM R tab) .nil)))
      (Env.cons (encC S W d) (Env.cons m r)) =
      mapL encSR (S ++ (piecesR (den R r) (den psL r) (d + 1) W (nthG [] (den tab r) m) ++
        [(tMain (den R r) (d + 1), (GK.orK, pwiresR S.length (nPieces (nthG [] (den tab r) m))))])) :=
    (den_app _ _ _).trans ((congrArg (List.append (mapL encSR S)) ((den_app _ _ _).trans
      ((congr (congrArg List.append ePc) (congrArg (fun a => [a]) eSl)).trans (Found.Pnp3146.map_app encSR
        (piecesR (den R r) (den psL r) (d + 1) W (nthG [] (den tab r) m))
        [(tMain (den R r) (d + 1), (GK.orK, pwiresR S.length (nPieces (nthG [] (den tab r) m))))]).symm))).trans
      (Found.Pnp3146.map_app encSR S _).symm)
  have eW : den (addT (lenT (G := crTy :: .nat :: G) (.fst (.var .z))) (lenT (ksT tab))) (Env.cons (encC S W d) (Env.cons m r)) =
      S.length + nPieces (nthG [] (den tab r) m) :=
    (den_add _ _ _).trans (congr (congrArg Nat.add eS) eKl)
  exact congr (congrArg Prod.mk eL) (congrArg (fun a => (([((a, false), true)] : List WR), Nat.succ d)) eW)

/-- moving the encoded slots by k. -/
theorem shS_list (k : Tm (srTy :: G) .nat) (r : Env G) (K : Nat) (hk : forall x, den k (Env.cons x r) = K) :
    forall S2 : List SR, mapL (fun x => den (shST k (.var .z)) (Env.cons x r)) (mapL encSR S2) = mapL encSR (S2.map (shS K))
  | [] => rfl
  | s :: S2 => by
    show den (shST k (.var .z)) (Env.cons (encSR s) r) :: mapL (fun x => den (shST k (.var .z)) (Env.cons x r)) (mapL encSR S2) =
      encSR (shS K s) :: mapL encSR (S2.map (shS K))
    exact congr (congrArg List.cons ((den_shST k (.var .z) (Env.cons (encSR s) r) s rfl).trans
      (congrArg (fun a => encSR (shS a s)) (hk (encSR s))))) (shS_list k r K hk S2)

theorem shW_list (k : Tm (wrTy :: G) .nat) (r : Env G) (K : Nat) (hk : forall x, den k (Env.cons x r) = K) :
    forall W2 : List WR, mapL (fun x => den (shWT k (.var .z)) (Env.cons x r)) W2 = W2.map (shW K)
  | [] => rfl
  | w :: W2 => by
    show den (shWT k (.var .z)) (Env.cons w r) :: mapL (fun x => den (shWT k (.var .z)) (Env.cons x r)) W2 =
      shW K w :: W2.map (shW K)
    exact congr (congrArg List.cons ((den_shWT k (.var .z) (Env.cons w r)).trans
      (congrArg (fun a => shW a w) (hk w)))) (shW_list k r K hk W2)

/-- a cons: the tail moves by the slot count of the head. -/
def consT : Tm (crTy :: crTy :: G) crTy :=
  .pair (appT (.fst (.var .z)) (mapGT (shST (ren (lenT (.fst (.var .z))) (wk1 srTy)) (.var .z)) (.fst (.var (.s .z)))))
    (.pair (appT (.fst (.snd (.var .z))) (mapGT (shWT (ren (lenT (.fst (.var .z))) (wk1 wrTy)) (.var .z)) (.fst (.snd (.var (.s .z))))))
      (maxT (.snd (.snd (.var .z))) (.snd (.snd (.var (.s .z))))))

theorem den_consT (r : Env G) (S1 S2 : List SR) (w1 : WR) (W2 : List WR) (d1 d2 : Nat) :
    den (consT (G := G)) (Env.cons (encC S1 [w1] d1) (Env.cons (encC S2 W2 d2) r)) =
      encC (S1 ++ S2.map (shS S1.length)) (w1 :: W2.map (shW S1.length)) (Nat.max d1 d2) := by
  have hk1 : forall x, den (ren (lenT (G := crTy :: crTy :: G) (.fst (.var .z))) (wk1 srTy))
      (Env.cons x (Env.cons (encC S1 [w1] d1) (Env.cons (encC S2 W2 d2) r))) = S1.length :=
    fun x => (den_wk1 srTy _ _ x).trans ((den_len _ _).trans (mapL_len encSR S1))
  have hk2 : forall x, den (ren (lenT (G := crTy :: crTy :: G) (.fst (.var .z))) (wk1 wrTy))
      (Env.cons x (Env.cons (encC S1 [w1] d1) (Env.cons (encC S2 W2 d2) r))) = S1.length :=
    fun x => (den_wk1 wrTy _ _ x).trans ((den_len _ _).trans (mapL_len encSR S1))
  have eA : den (appT (G := crTy :: crTy :: G) (.fst (.var .z)) (mapGT (shST (ren (lenT (.fst (.var .z))) (wk1 srTy)) (.var .z)) (.fst (.var (.s .z)))))
      (Env.cons (encC S1 [w1] d1) (Env.cons (encC S2 W2 d2) r)) = mapL encSR (S1 ++ S2.map (shS S1.length)) :=
    (den_app _ _ _).trans ((congrArg (List.append (mapL encSR S1)) ((den_mapGT _ _ _).trans (shS_list _ _ S1.length hk1 S2))).trans
      (Found.Pnp3146.map_app encSR S1 _).symm)
  have eB : den (appT (G := crTy :: crTy :: G) (.fst (.snd (.var .z))) (mapGT (shWT (ren (lenT (.fst (.var .z))) (wk1 wrTy)) (.var .z)) (.fst (.snd (.var (.s .z))))))
      (Env.cons (encC S1 [w1] d1) (Env.cons (encC S2 W2 d2) r)) = w1 :: W2.map (shW S1.length) :=
    (den_app _ _ _).trans (congrArg (List.append [w1]) ((den_mapGT _ _ _).trans (shW_list _ _ S1.length hk2 W2)))
  have eC : den (maxT (H := crTy :: crTy :: G) (.snd (.snd (.var .z))) (.snd (.snd (.var (.s .z)))))
      (Env.cons (encC S1 [w1] d1) (Env.cons (encC S2 W2 d2) r)) = Nat.max d1 d2 := den_maxT _ _ _
  exact congr (congrArg Prod.mk eA) (congr (congrArg Prod.mk eB) eC)

/-- the algebra of the relative slot compiler. -/
def crOps (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) : Ops G crTy :=
  { opVar := .pair .nil (.pair (.cons (.pair (.pair (.var .z) .ff) .ff) .nil) .zero),
    opNeg := .pair (.fst (.var .z)) (.pair (mapGT (negWT (.var .z)) (.fst (.snd (.var .z)))) (.snd (.snd (.var .z)))),
    opAnd := gateT R 0, opOr := gateT R 1, opMod := modT R psL tab,
    opNil := .pair .nil (.pair .nil .zero), opCons := consT, opDflt := .pair .nil (.pair .nil .zero) }

section
variable (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G)
  (fac : Nat -> List (Nat × Nat))

mutual
/-- **the fold value of a formula is its relative slots, output wire and depth.** -/
theorem sem_crA : forall f : AF, ModsOK (fun m => nthG [] (den tab r) m = fac m) f ->
    semA (alOf (crOps R psL tab) r) f =
      encC (compRF (den R r) (den psL r) fac f).1 [(compRF (den R r) (den psL r) fac f).2] (dpA f)
  | .var _, _ => rfl
  | .neg f, h =>
    (congrArg (fun v => den (crOps R psL tab).opNeg (Env.cons v r)) (sem_crA f h)).trans
      (congrArg (fun ws => (mapL encSR (compRF (den R r) (den psL r) fac f).1, (ws, dpA f)))
        ((den_mapGT _ _ _).trans (congrArg (fun a => [a]) (den_negWT (.var .z) (Env.cons (compRF (den R r) (den psL r) fac f).2 _)))))
  | .andG l, h =>
    (congrArg (fun v => den (gateT R 0) (Env.cons v r)) (sem_crL l h)).trans (den_gateT R 0 GK.andK rfl r _ _ _)
  | .orG l, h =>
    (congrArg (fun v => den (gateT R 1) (Env.cons v r)) (sem_crL l h)).trans (den_gateT R 1 GK.orK rfl r _ _ _)
  | .modG m l, h =>
    (congrArg (fun v => den (modT R psL tab) (Env.cons v (Env.cons (t := .nat) m r))) (sem_crL l h.2)).trans
      ((den_modT R psL tab r m _ _ _).trans (congrArg (fun ks : List (Nat × Nat) =>
        encC ((compRL (den R r) (den psL r) fac l).1 ++ (piecesR (den R r) (den psL r) (dpL l + 1) (compRL (den R r) (den psL r) fac l).2 ks ++
          [(tMain (den R r) (dpL l + 1), (GK.orK, pwiresR (compRL (den R r) (den psL r) fac l).1.length (nPieces ks)))]))
          [(((compRL (den R r) (den psL r) fac l).1.length + nPieces ks, false), true)] (dpL l + 1)) h.1))
theorem sem_crL : forall l : AFL, ModsOKL (fun m => nthG [] (den tab r) m = fac m) l ->
    semL (alOf (crOps R psL tab) r) l = encC (compRL (den R r) (den psL r) fac l).1 (compRL (den R r) (den psL r) fac l).2 (dpL l)
  | .nil, _ => rfl
  | .cons f l, h =>
    (congr (congrArg (fun a b => den (consT (G := G)) (Env.cons a (Env.cons b r))) (sem_crA f h.1)) (sem_crL l h.2)).trans
      (den_consT r _ _ _ _ _ _)
end
end

end Found.Pnp3336

#print axioms Found.Pnp3336.mapL_len
#print axioms Found.Pnp3336.npl
#print axioms Found.Pnp3336.den_slotT
#print axioms Found.Pnp3336.den_gateT
#print axioms Found.Pnp3336.den_modT
#print axioms Found.Pnp3336.shS_list
#print axioms Found.Pnp3336.shW_list
#print axioms Found.Pnp3336.den_consT
#print axioms Found.Pnp3336.sem_crA
#print axioms Found.Pnp3336.sem_crL
