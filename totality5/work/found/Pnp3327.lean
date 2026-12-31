/-
  T330 piece 3327. found/Pnp3327 -- chain 3, step C3-7 s4 (18t-11h-8): the gate polynomials of a layer as a TL term.
  Window 4's gQ k gs s i is the gate polynomial of gate i of the layer gs, empty past the end. On the code of a layer
  (the list of gate codes encLG), gQT reads gate i with the pass gate (passK, []) as default (drop_map, head_map) and
  picks the empty polynomial past the end (gQ_drop), so it reads back to gQ (den_gQT).
    * drop_nil, drop_map, head_map, gQ_drop, d0T, gQT, den_gQT.
  CIC dependence: none.
-/
import found.Pnp3326
import lib.acc.AccDepthSeed
namespace Found.Pnp3327
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (bleT den_ble)
open Found.Pnp2989 (lenT den_len)
open Found.Pnp3304 (lgTy encLG passT)
open Found.Pnp3310 (nthGT)
open Found.Pnp3313 (pTy decP)
open Found.Pnp3323 (dropG den_nthGD)
open Found.Pnp3326 (decP_bite gatePolT den_gatePolT)
open LibAccLayerC (GK LG nthL)
open LibAccGatePolL (gatePol)
open LibAccDepthSeed (gQ)

theorem drop_nil {A : Type} : forall i : Nat, dropG i ([] : List A) = []
  | 0 => rfl
  | i + 1 => drop_nil (A := A) i

theorem drop_map {A B : Type} (f : A -> B) : forall (i : Nat) (l : List A), dropG i (l.map f) = (dropG i l).map f
  | 0, _ => rfl
  | i + 1, [] => (drop_nil (A := B) i).trans (congrArg (List.map f) (drop_nil (A := A) i)).symm
  | i + 1, _ :: l => drop_map f i l

theorem head_map {A B : Type} (f : A -> B) (d : A) : forall l : List A,
    lcase (f d) (fun x _ => x) (l.map f) = f (lcase d (fun x _ => x) l)
  | [] => rfl
  | _ :: _ => rfl

theorem gQ_drop (k : Nat) (s : List (List Nat)) (d : LG) : forall (gs : List LG) (i : Nat),
    gQ k gs s i = bite [] (gatePol k (lcase d (fun x _ => x) (dropG i gs)) s) (Nat.ble gs.length i)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: gs, i + 1 => gQ_drop k s d gs i

variable {G : List Ty}

/-- the code of the pass gate with no wires. -/
def d0T : Tm G lgTy := .pair passT .nil

/-- the gate polynomial of gate i of a layer code, empty past the end. -/
def gQT (k : Tm G .nat) (gs : Tm G (.list lgTy)) (s : Tm G (.list (.list .nat))) (i : Tm G .nat) : Tm G pTy :=
  .ite (bleT (lenT gs) i) .nil (gatePolT k (nthGT d0T gs i) s)

theorem den_gQT (k : Tm G .nat) (gsT : Tm G (.list lgTy)) (s : Tm G (.list (.list .nat))) (i : Tm G .nat) (r : Env G)
    (gs : List LG) (h : den gsT r = gs.map encLG) :
    decP (den (gQT k gsT s i) r) = gQ (den k r) gs (den s r) (den i r) := by
  have hg : den (nthGT d0T gsT i) r = encLG (lcase (GK.passK, []) (fun x _ => x) (dropG (den i r) gs)) := by
    refine (den_nthGD d0T gsT i r).trans ?_
    refine (congrArg (fun l : List (Ty.D lgTy) => lcase (encLG (GK.passK, [])) (fun x _ => x) (dropG (den i r) l)) h).trans ?_
    refine (congrArg (fun l : List (Ty.D lgTy) => lcase (encLG (GK.passK, [])) (fun x _ => x) l) (drop_map encLG (den i r) gs)).trans ?_
    exact head_map encLG (GK.passK, []) (dropG (den i r) gs)
  refine (decP_bite _ _ _).trans ?_
  refine Eq.trans ?_ (gQ_drop (den k r) (den s r) (GK.passK, []) gs (den i r)).symm
  refine congr (congrArg (bite []) (den_gatePolT k _ s r _ hg)) ((den_ble _ _ r).trans ?_)
  exact congrArg (fun u => Nat.ble u (den i r)) ((den_len gsT r).trans ((congrArg List.length h).trans (Found.Pnp3088.map_len encLG gs)))

end Found.Pnp3327

#print axioms Found.Pnp3327.drop_nil
#print axioms Found.Pnp3327.drop_map
#print axioms Found.Pnp3327.head_map
#print axioms Found.Pnp3327.gQ_drop
#print axioms Found.Pnp3327.den_gQT
