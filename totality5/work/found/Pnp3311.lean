/-
  T330 piece 3311. found/Pnp3311 -- chain 3, step C3-7 s4 (18t-11g): window 4's product list prodL' (AccProdBad), one
  tuple from each layer's list, and the length lenS (AccTopOne) as TL terms. prodT runs listrec over the layer lists and
  at each layer V puts every tuple of V in front of every earlier choice (bindGT and mapGT of Pnp3150); bindL and mapL
  respect pointwise equal functions (bind_congr, map_congr of Pnp3146), so the meaning of prodT is prodL' (den_prodT); lenS is the
  list length (lenS_eq, den_lenS).
    * tTy, prodT, den_prodT, lenS_eq, den_lenS.
  CIC dependence: none.
-/
import found.Pnp3310
import found.Pnp3146
import lib.acc.AccProdBad
import lib.acc.AccTopOne
namespace Found.Pnp3311
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (lrec_congr)
open Found.Pnp2989 (lenT den_len)
open Found.Pnp3150 (mapGT den_mapGT bindGT den_bindGT)
open Found.Pnp3310 (vTy)
open LibAccFqRounds (mapL bindL)
open Found.Pnp3146 (map_congr bind_congr)

/-- a tuple: a list of index lists. -/
def tTy : Ty := .list (.list .nat)

variable {G : List Ty}

/-- **window 4's product list as a TL term.** -/
def prodT (Vs : Tm G (.list vTy)) : Tm G (.list (.list tTy)) :=
  .listrec Vs (.cons .nil .nil)
    (bindGT (mapGT (.cons (.var (.s .z)) (.var .z)) (.var (.s .z))) (.var (.s .z)))

theorem den_prodT (Vs : Tm G (.list vTy)) (r : Env G) : den (prodT Vs) r = LibAccProdBad.prodL' (den Vs r) := by
  have hstep : forall (V : Ty.D vTy) (tl : Ty.D (.list vTy)) (acc : Ty.D (.list (.list tTy))),
      den (bindGT (G := .list (.list tTy) :: vTy :: .list vTy :: G) (mapGT (.cons (.var (.s .z)) (.var .z)) (.var (.s .z))) (.var (.s .z)))
        (Env.cons acc (Env.cons V (Env.cons tl r))) = bindL (fun t => mapL (fun s => t :: s) acc) V := by
    intro V tl acc
    refine (den_bindGT _ _ _).trans ?_
    exact bind_congr _ _ (fun t => (den_mapGT _ _ _).trans (map_congr _ _ (fun _ => rfl) acc)) V
  show lrec [[]] _ (den Vs r) = _
  refine (lrec_congr [[]] _ (fun V _ acc => bindL (fun t => mapL (fun s => t :: s) acc) V) hstep (den Vs r)).trans ?_
  exact aux (den Vs r)
where
  aux : forall l : List (List (List (List Nat))),
      lrec [[]] (fun V _ acc => bindL (fun t => mapL (fun s => t :: s) acc) V) l = LibAccProdBad.prodL' l
    | [] => rfl
    | V :: l => by
      show bindL (fun t => mapL (fun s => t :: s) (lrec [[]] _ l)) V = bindL (fun t => mapL (fun s => t :: s) (LibAccProdBad.prodL' l)) V
      rw [aux l]

theorem lenS_eq {A : Type} : forall l : List A, LibAccTopOne.lenS l = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (lenS_eq l)

theorem den_lenS {t : Ty} (a : Tm G (.list t)) (r : Env G) : den (lenT a) r = LibAccTopOne.lenS (den a r) :=
  (den_len a r).trans (lenS_eq (den a r)).symm

end Found.Pnp3311

#print axioms Found.Pnp3311.den_prodT
#print axioms Found.Pnp3311.lenS_eq
#print axioms Found.Pnp3311.den_lenS
