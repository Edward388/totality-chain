/-
  T330 piece 3418. found/Pnp3418 -- chain 3, step 18t-11h-20x(b4d-2): the value bound of the MOD gate step.
  The MOD gate step modT R psL tab appends to the slot list the piece slots of the certificate and the main slot, and
  returns the single wire to the main slot with depth d + 1. If the number bounds of vb_slotM and vb_piecesRT hold,
  R, psL and tab have value bound W and the codes of the current value, of m, of the empty certificate and of the
  result are at most W, every value met is at most W (vb_modT): the codes of the parts of the result are at most
  the code of the result.
    * vb_modT.
  CIC dependence: none.
-/
import found.Pnp3417
namespace Found.Pnp3418
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (addT)
open Found.Pnp2987 (ren den_ren)
open Found.Pnp2989 (appT den_app lenT den_len)
open Found.Pnp3001 (VB)
open Found.Pnp3150 (mapGT den_mapGT)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3334 (wrTy srTy pieceT piecesRT)
open Found.Pnp3336 (crTy ksT slotM modT)
open Found.Pnp3404 (cl cr)
open LibAccPrimeList (idxOf)
open LibAccFqRounds (mapL)

variable {G : List Ty}

/-- **the value bound of the MOD gate step.** -/
theorem vb_modT (W M : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (R : Tm G .nat) (psL : Tm G (.list .nat))
    (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G) (c : Ty.D crTy) (m : Ty.D .nat)
    (hR : VB W R r) (hps : VB W psL r) (htab : VB W tab r) (hm : (cV (vc .nat m)).length <= W)
    (hn : (cV (vc (.list (.prod .nat .nat)) ([] : Ty.D (.list (.prod .nat .nat))))).length <= W)
    (hc : (cV (vc crTy c)).length <= W)
    (bR : Nat.le (Nat.succ (den R r)) M) (bd : Nat.le (Nat.succ c.2.2) M)
    (bm : Nat.le (Nat.mul (Nat.succ (den R r)) (Nat.succ c.2.2)) M)
    (bmp : Nat.le (Nat.mul (Nat.succ (den R r)) (Nat.sub (Nat.succ c.2.2) 1)) M)
    (bS : c.1.length <= M) (bK : (den (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))).length <= M)
    (bsc : Nat.le (Nat.add c.1.length (den (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))).length) M)
    (bke : forall ke : Ty.D (.prod .nat .nat), List.Mem ke (den (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))) ->
      Nat.le (Nat.add (Nat.mul (Nat.succ (den R r)) (Nat.sub (Nat.succ c.2.2) 1)) (Nat.succ (idxOf ke.1 (den psL r)))) M /\
        Nat.le (Nat.succ ke.1) M /\ Nat.le ke.2 M)
    (bps : forall y : Nat, List.Mem y (den psL r) -> Nat.le y M) (bl : Nat.le (Nat.succ (den psL r).length) M)
    (hout : (cV (vc crTy (den (modT R psL tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))))).length <= W) :
    VB W (modT R psL tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) := by
  have hM : 6 * M + 2 <= W := Found.Pnp3159.le3 (6 * M + 2) W h3
  have aR := Found.Pnp3011.vb_ren W R (wk2 (a := crTy) (b := .nat)) r _ (agree_wk2 (a := crTy) (b := .nat) r c m) hR
  have aP := Found.Pnp3011.vb_ren W psL (wk2 (a := crTy) (b := .nat)) r _ (agree_wk2 (a := crTy) (b := .nat) r c m) hps
  have eR : den (ren R (wk2 (a := crTy) (b := .nat))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) = den R r := den_ren R _ r _ (agree_wk2 (a := crTy) (b := .nat) r c m)
  have eP : den (ren psL (wk2 (a := crTy) (b := .nat))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) = den psL r := den_ren psL _ r _ (agree_wk2 (a := crTy) (b := .nat) r c m)
  have c1 := Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) c) hc
  have c2 := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) c) hc
  have c21 := Nat.le_trans (cl (a := .list wrTy) (b := .nat) c.2) c2
  have c22 := Nat.le_trans (cr (a := .list wrTy) (b := .nat) c.2) c2
  have hD : VB W (G := crTy :: .nat :: G) (.succ (.snd (.snd (.var .z)))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) :=
    ⟨Found.Pnp3002.nb M W hM _ bd, ⟨c22, ⟨c2, hc⟩⟩⟩
  have hf : VB W (G := crTy :: .nat :: G) (.fst (.var .z)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) := ⟨c1, hc⟩
  have hWt : VB W (G := crTy :: .nat :: G) (.fst (.snd (.var .z))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) := ⟨c21, ⟨c2, hc⟩⟩
  have hK := Found.Pnp3417.vb_ksT W tab r c m htab hm hn
  -- the codes of the parts of the result
  have oA : (cV (vc (.list srTy) (den (appT (G := crTy :: .nat :: G) (.fst (.var .z)) (appT (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (.cons (slotM R tab) .nil))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))))).length <= W :=
    Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) (den (modT R psL tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))) hout
  have oB := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) (den (modT R psL tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))) hout
  have hs2 : (cV (vcL (vc srTy) (List.append (den (G := crTy :: .nat :: G) (.fst (.var .z)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))
      (den (appT (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (.cons (slotM R tab) .nil)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))))).length <= W :=
    Nat.le_trans (Nat.le_of_eq (congrArg (fun l : Ty.D (.list srTy) => (cV (vc (.list srTy) l)).length) (den_app (G := crTy :: .nat :: G) (.fst (.var .z)) (appT (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (.cons (slotM R tab) .nil)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))).symm)) oA
  have oT : (cV (vc (.list srTy) (den (appT (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (.cons (slotM R tab) .nil)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))))).length <= W :=
    Nat.le_trans (Found.Pnp3405.code_suf (t := srTy) _ c.1) hs2
  have hs1 : (cV (vcL (vc srTy) (List.append (den (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))) (den (G := crTy :: .nat :: G) (.cons (slotM R tab) .nil) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))))).length <= W :=
    Nat.le_trans (Nat.le_of_eq (congrArg (fun l : Ty.D (.list srTy) => (cV (vc (.list srTy) l)).length) (den_app (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (.cons (slotM R tab) .nil) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))).symm)) oT
  have oS1 : (cV (vc (.list srTy) ([den (slotM R tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))] : Ty.D (.list srTy)))).length <= W :=
    Nat.le_trans (Found.Pnp3405.code_suf (t := srTy) _ (den (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))) hs1
  have oS : (cV (vc srTy (den (slotM R tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))))).length <= W :=
    Nat.le_trans (Found.Pnp3404.memc (t := srTy) _ _ (List.Mem.head _)) oS1
  have oN : (cV (vc (.list srTy) ([] : Ty.D (.list srTy)))).length <= W := Nat.le_trans (Found.Pnp3154.code_tail srTy _ _) oS1
  have oP : (cV (vc (.list srTy) (den (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))))).length <= W :=
    Nat.le_trans (Found.Pnp3155.code_app_l srTy _ (den (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))) hs1
  have oPm : (cV (vc (.list srTy) (mapL (fun x => den (pieceT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z)))) (Env.cons x (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))) (den (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))))).length <= W :=
    Nat.le_trans (Nat.le_of_eq (congrArg (fun l : Ty.D (.list srTy) => (cV (vc (.list srTy) l)).length) (den_mapGT (pieceT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z)))) (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))).symm)) oP
  have hSlot := Found.Pnp3417.vb_slotM W M h8 h3 R tab r c m hR htab hm hn hc bR bd bm bS bK bsc oS
  have hPc : VB W (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) :=
    Found.Pnp3416.vb_piecesRT W M h8 h3 _ _ _ _ (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) aR hD aP hWt hK
      (Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ eR)) bR) bd
      (Nat.le_trans (Nat.le_of_eq (congrArg (fun a : Nat => Nat.mul (Nat.succ a) (Nat.sub (Nat.succ c.2.2) 1)) eR)) bmp)
      (fun ke hke => ⟨Nat.le_trans (Nat.le_of_eq ((congrArg (fun a : Nat =>
        Nat.add (Nat.mul (Nat.succ a) (Nat.sub (Nat.succ c.2.2) 1)) (Nat.succ (idxOf ke.1 (den (ren psL (wk2 (a := crTy) (b := .nat))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))))) eR).trans
        (congrArg (fun l : List Nat => Nat.add (Nat.mul (Nat.succ (den R r)) (Nat.sub (Nat.succ c.2.2) 1)) (Nat.succ (idxOf ke.1 l))) eP)))
        (bke ke hke).1,
        (bke ke hke).2.1, (bke ke hke).2.2⟩)
      (fun y hy => bps y (Eq.mp (congrArg (fun l : List Nat => List.Mem y l) eP) hy))
      (Nat.le_trans (Nat.le_of_eq (congrArg (fun l : List Nat => Nat.succ l.length) eP)) bl) oN oPm
  have hA := Found.Pnp3003.vb_app W (G := crTy :: .nat :: G) (.fst (.var .z)) (appT (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (.cons (slotM R tab) .nil)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) hf
    (Found.Pnp3003.vb_app W (piecesRT (ren R (wk2 (a := crTy) (b := .nat))) (.succ (.snd (.snd (.var .z)))) (ren psL (wk2 (a := crTy) (b := .nat))) (.fst (.snd (.var .z))) (ksT tab)) (.cons (slotM R tab) .nil) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) hPc ⟨oS1, hSlot, oN⟩ hs1) hs2
  -- the wire and the depth
  have oB1 := Nat.le_trans (cl (a := .list wrTy) (b := .nat) _) oB
  have ow := Nat.le_trans (Found.Pnp3404.memc (t := wrTy) _ _ (List.Mem.head _)) oB1
  have oNw := Nat.le_trans (Found.Pnp3154.code_tail wrTy _ _) oB1
  have ow1 := Nat.le_trans (cl (a := .prod .nat .bool) (b := .bool) _) ow
  have hs := Found.Pnp3003.vb_len W (G := crTy :: .nat :: G) (.fst (.var .z)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) hf (Found.Pnp3417.six M W _ hM bS)
  have hcL := Found.Pnp3003.vb_len W (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) hK (Found.Pnp3417.six M W _ hM bK)
  have hsc : Nat.le (Nat.add (den (lenT (G := crTy :: .nat :: G) (.fst (.var .z))) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))) (den (lenT (ksT tab)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)))) M :=
    Nat.le_trans (Nat.le_of_eq (congr (congrArg Nat.add (den_len (G := crTy :: .nat :: G) (.fst (.var .z)) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))))
      (den_len (ksT tab) (Env.cons (t := crTy) c (Env.cons (t := .nat) m r))))) bsc
  have hAdd := Found.Pnp3002.vb_add M W hM _ _ (Env.cons (t := crTy) c (Env.cons (t := .nat) m r)) hs hcL hsc
  have b8 : forall b : Bool, (cV (vc .bool b)).length <= W := fun b => Nat.le_trans (Found.Pnp2999.cvB_le b) h8
  exact ⟨hout, hA, ⟨oB, ⟨oB1, ⟨ow, ⟨ow1, hAdd, b8 false⟩, b8 true⟩, oNw⟩, hD⟩⟩

end Found.Pnp3418

#print axioms Found.Pnp3418.vb_modT
