/-
  T330 piece 3326. found/Pnp3326 -- chain 3, step C3-7 s4 (18t-11h-7): wire polynomials and gate polynomials as TL terms.
  wirePolT reads a wire (index, negation flag) as x_i or 1 - x_i (den_wirePolT, window 4's wirePol); wireQT ws j is
  the wire polynomial of wire j of ws, empty past the end (den_wireQT, window 4's wireQ, with wireQ_drop: nthW read
  through dropG). rangeAT n is the list 0, ..., n - 1 (den_rangeAT). sel4T picks one of four terms by a tag 0, 1, 2, >= 3
  (den_sel4). gatePolWT k g s picks andRS, orRS, the pass polynomial or modPeI by the kind tag of the gate code g
  (den_gatePolWT for g = encLG of a gate), and gatePolT substitutes the wire polynomials into it (den_gatePolT): window
  4's gatePolW and gatePol.
    * wp_bite, decP_bite, wirePolT, den_wirePolT, wireQ_drop, wireQT, den_wireQT, range_snoc, rangeAT, den_rangeAT,
      ncase4, sel4T, den_sel4, gatePolWT, den_gatePolWT, substI_congr, gatePolT, den_gatePolT.
  CIC dependence: none.
-/
import found.Pnp3324
import found.Pnp3304
import lib.acc.AccGatePolL
namespace Found.Pnp3326
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (bleT den_ble)
open Found.Pnp2987 (ren den_ren wk1 agree_wk1 lift agree_lift)
open Found.Pnp2989 (appT den_app lenT den_len)
open Found.Pnp3304 (gkTy lgTy encGK encLG wk3 agree_wk3)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3310 (nthGT)
open Found.Pnp3313 (pTy cTy decP varT)
open Found.Pnp3319 (substIT den_substIT)
open Found.Pnp3322 (notIT den_notIT orRST den_orRST andRST den_andRST)
open Found.Pnp3323 (dropG den_nthGD)
open Found.Pnp3324 (modPeIT den_modPeIT)
open LibAccLayerC (GK LG)
open LibAccGateI (varI notI)
open LibAccGatePolL (rangeFrom gatePolW gatePol)
open LibAccWirePol (wirePol nthW wireQ)

theorem wp_bite (a : Nat) : forall b : Bool, wirePol (a, b) = bite (notI (varI a)) (varI a) b
  | true => rfl
  | false => rfl

theorem decP_bite (x y : List ((Nat × Nat) × List Nat)) : forall b : Bool, decP (bite x y b) = bite (decP x) (decP y) b
  | true => rfl
  | false => rfl

variable {G : List Ty}

def wirePolT (w : Tm G (.prod .nat .bool)) : Tm G pTy := .ite (.snd w) (notIT (varT (.fst w))) (varT (.fst w))

theorem den_wirePolT (w : Tm G (.prod .nat .bool)) (r : Env G) : decP (den (wirePolT w) r) = wirePol (den w r) := by
  refine (decP_bite _ _ (den w r).2).trans ?_
  refine Eq.trans ?_ (wp_bite (den w r).1 (den w r).2).symm
  exact congrArg (fun q => bite q (varI (den w r).1) (den w r).2) (den_notIT _ r)

theorem wireQ_drop (d : Nat × Bool) : forall (ws : List (Nat × Bool)) (j : Nat),
    wireQ ws j = bite [] (wirePol (lcase d (fun x _ => x) (dropG j ws))) (Nat.ble ws.length j)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ws, j + 1 => wireQ_drop d ws j

/-- the wire polynomial of wire j of ws, empty past the end. -/
def wireQT (ws : Tm G (.list (.prod .nat .bool))) (j : Tm G .nat) : Tm G pTy :=
  .ite (bleT (lenT ws) j) .nil (wirePolT (nthGT (.pair .zero .ff) ws j))

theorem den_wireQT (ws : Tm G (.list (.prod .nat .bool))) (j : Tm G .nat) (r : Env G) :
    decP (den (wireQT ws j) r) = wireQ (den ws r) (den j r) := by
  refine (decP_bite _ _ _).trans ?_
  refine Eq.trans ?_ (wireQ_drop ((0 : Nat), false) (den ws r) (den j r)).symm
  refine congr (congrArg (bite []) ((den_wirePolT _ r).trans ?_)) ((den_ble _ _ r).trans ?_)
  · exact congrArg wirePol (den_nthGD (.pair .zero .ff) ws j r)
  · exact congrArg (fun u => Nat.ble u (den j r)) (den_len ws r)

theorem range_snoc : forall (i j : Nat), rangeFrom j (i + 1) = rangeFrom j i ++ [j + i]
  | 0, _ => rfl
  | i + 1, j => by
    show j :: rangeFrom (j + 1) (i + 1) = j :: (rangeFrom (j + 1) i ++ [j + (i + 1)])
    rw [range_snoc i (j + 1), Nat.succ_add]
    rfl

/-- the list 0, ..., n - 1. -/
def rangeAT (n : Tm G .nat) : Tm G (.list .nat) := .natrec n .nil (appT (.var .z) (.cons (.var (.s .z)) .nil))

theorem den_rangeAT (n : Tm G .nat) (r : Env G) : den (rangeAT n) r = rangeFrom 0 (den n r) := by
  show nrec [] (fun i acc => den (appT (G := .list .nat :: .nat :: G) (.var .z) (.cons (.var (.s .z)) .nil)) (Env.cons acc (Env.cons i r))) (den n r) = _
  generalize den n r = m
  induction m with
  | zero => rfl
  | succ m ih =>
    refine (den_app (G := .list .nat :: .nat :: G) _ _ _).trans ?_
    show List.append (nrec _ _ m) [m] = rangeFrom 0 (m + 1)
    refine (congrArg (fun l : List Nat => List.append l [m]) ih).trans ?_
    rw [range_snoc m 0, Nat.zero_add]
    rfl

/-- one of four values by a tag 0, 1, 2 or at least 3. -/
def ncase4 {A : Type} (a b c d : A) : Nat -> A
  | 0 => a
  | 1 => b
  | 2 => c
  | _ + 3 => d

def sel4T {t : Ty} (n : Tm G .nat) (A B C D : Tm G t) : Tm G t :=
  .natcase n A (.natcase (.var .z) (ren B (wk1 .nat))
    (.natcase (.var .z) (ren C (wk2 (a := .nat) (b := .nat))) (ren D (wk3 (a := .nat) (b := .nat) (c := .nat)))))

theorem den_sel4 {t : Ty} (n : Tm G .nat) (A B C D : Tm G t) (r : Env G) :
    den (sel4T n A B C D) r = ncase4 (den A r) (den B r) (den C r) (den D r) (den n r) := by
  show ncase (den A r) (fun i => ncase (den (ren B (wk1 .nat)) (Env.cons i r)) (fun i2 =>
    ncase (den (ren C (wk2 (a := .nat) (b := .nat))) (Env.cons i2 (Env.cons i r)))
      (fun i3 => den (ren D (wk3 (a := .nat) (b := .nat) (c := .nat))) (Env.cons i3 (Env.cons i2 (Env.cons i r)))) i2) i) (den n r) = _
  cases den n r with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => exact Found.Pnp2987.den_wk1 .nat B r (0 : Nat)
    | succ m =>
      cases m with
      | zero => exact den_ren C _ r _ (agree_wk2 (a := .nat) (b := .nat) r (0 : Nat) (1 : Nat))
      | succ m => exact den_ren D _ r _ (agree_wk3 (a := .nat) (b := .nat) (c := .nat) r m (0 : Nat) (1 : Nat))

/-- window 4's gate polynomial over its own wires, by the kind tag. -/
def gatePolWT (k : Tm G .nat) (g : Tm G lgTy) (s : Tm G (.list (.list .nat))) : Tm G pTy :=
  sel4T (.fst (.fst g))
    (andRST k (rangeAT (lenT (.snd g))) s)
    (orRST k (rangeAT (lenT (.snd g))) s)
    (.natcase (lenT (.snd g)) .nil (varT .zero))
    (modPeIT k (.snd (.snd (.fst g))) (rangeAT (lenT (.snd g))))

theorem den_gatePolWT (k : Tm G .nat) (gt : Tm G lgTy) (s : Tm G (.list (.list .nat))) (r : Env G) (g : LG)
    (h : den gt r = encLG g) : decP (den (gatePolWT k gt s) r) = gatePolW (den k r) g (den s r) := by
  have hws : den (G := G) (Tm.snd gt) r = g.2 := congrArg Prod.snd h
  have hn : den (lenT (Tm.snd gt)) r = g.2.length := (den_len _ r).trans (congrArg List.length hws)
  have hys : den (rangeAT (lenT (Tm.snd gt))) r = rangeFrom 0 g.2.length := (den_rangeAT _ r).trans (congrArg (rangeFrom 0) hn)
  refine (congrArg decP (den_sel4 _ _ _ _ _ r)).trans ?_
  have ht : den (G := G) (Tm.fst (Tm.fst gt)) r = (encGK g.1).1 := congrArg (fun x => x.1.1) h
  rw [ht]
  cases g with
  | mk kind ws =>
    cases kind with
    | andK =>
      refine (den_andRST _ _ _ r).trans ?_
      exact congrArg (fun u => LibAccAndRS.andRS (den k r) u (den s r)) hys
    | orK =>
      refine (den_orRST _ _ _ r).trans ?_
      exact congrArg (fun u => LibAccOrRS.orRS (den k r) u (den s r)) hys
    | passK =>
      show decP (ncase [] (fun i => den (G := .nat :: G) (varT .zero) (Env.cons i r)) (den (lenT (Tm.snd gt)) r)) = _
      rw [hn]
      cases ws with
      | nil => rfl
      | cons _ _ => rfl
    | modK p e =>
      refine (den_modPeIT _ _ _ r).trans ?_
      have he : den (G := G) (Tm.snd (Tm.snd (Tm.fst gt))) r = e := congrArg (fun x => x.1.2.2) h
      exact (congrArg (fun u => LibAccGateI.modPeI (den k r) u (den (rangeAT (lenT (Tm.snd gt))) r)) he).trans
        (congrArg (fun u => LibAccGateI.modPeI (den k r) e u) hys)

theorem substI_congr (Qf Qg : Nat -> List (Int × List Nat)) (h : forall i, Qf i = Qg i) :
    forall P : List (Int × List Nat), LibAccSubstI.substI Qf P = LibAccSubstI.substI Qg P
  | [] => rfl
  | (c, ms) :: P => by
    show LibAccGateI.scI c (LibAccSubstI.prodI Qf ms) ++ LibAccSubstI.substI Qf P =
      LibAccGateI.scI c (LibAccSubstI.prodI Qg ms) ++ LibAccSubstI.substI Qg P
    rw [Found.Pnp3319.prodI_congr Qf Qg h ms, substI_congr Qf Qg h P]

/-- window 4's gate polynomial over the layer below. -/
def gatePolT (k : Tm G .nat) (g : Tm G lgTy) (s : Tm G (.list (.list .nat))) : Tm G pTy :=
  substIT (wireQT (ren (.snd g) (wk1 .nat)) (.var .z)) (gatePolWT k g s)

theorem den_gatePolT (k : Tm G .nat) (gt : Tm G lgTy) (s : Tm G (.list (.list .nat))) (r : Env G) (g : LG)
    (h : den gt r = encLG g) : decP (den (gatePolT k gt s) r) = gatePol (den k r) g (den s r) := by
  refine (den_substIT _ _ r).trans ?_
  rw [den_gatePolWT k gt s r g h]
  exact substI_congr _ _ (fun i => (den_wireQT _ (.var .z) (Env.cons i r)).trans
    (congrArg (fun u => wireQ u i) ((Found.Pnp2987.den_wk1 .nat (Tm.snd gt) r i).trans (congrArg Prod.snd h)))) _

end Found.Pnp3326

#print axioms Found.Pnp3326.wp_bite
#print axioms Found.Pnp3326.decP_bite
#print axioms Found.Pnp3326.den_wirePolT
#print axioms Found.Pnp3326.wireQ_drop
#print axioms Found.Pnp3326.den_wireQT
#print axioms Found.Pnp3326.range_snoc
#print axioms Found.Pnp3326.den_rangeAT
#print axioms Found.Pnp3326.den_sel4
#print axioms Found.Pnp3326.den_gatePolWT
#print axioms Found.Pnp3326.substI_congr
#print axioms Found.Pnp3326.den_gatePolT
