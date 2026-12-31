/-
  T330 piece 3310. found/Pnp3310 -- chain 3, step C3-7 s4 (18t-11f): window 4's per-layer tuple lists vecsOf F Gl
  (AccMixedField) with F the lookup in a table ST, as a TL term. nthGT is the k-th entry of a list as a TL term
  (den_nthGT), and vecsT maps it over the coded layer list (mapGT, Pnp3150), so its meaning is vecsOf (nthG [] ST) Gl
  (den_vecsT); this is the table form vecsOfT of AccSatT whenever every layer's k lies inside the table.
    * vTy, nthG, nthGT, den_nthGT, drop_tail, nth_tail, vecsT, vecs_aux, den_vecsT.
  CIC dependence: none.
-/
import found.Pnp3306
import found.Pnp3150
import lib.acc.AccMixedField
namespace Found.Pnp3310
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 den_wk1)
open Found.Pnp2989 (hdT tlT)
open Found.Pnp3150 (mapGT den_mapGT)
open Found.Pnp3306 (glTy encGL)
open LibAccLayerC (LG)
open LibAccFqRounds (mapL)

/-- a layer's tuple list. -/
def vTy : Ty := .list (.list (.list .nat))

/-- the i-th entry with default d. -/
def nthG {A : Type} (d : A) (a : List A) (i : Nat) : A :=
  lcase d (fun x _ => x) (nrec a (fun _ acc => lcase [] (fun _ tl => tl) acc) i)

variable {G : List Ty}

def nthGT {t : Ty} (d : Tm G t) (a : Tm G (.list t)) (i : Tm G .nat) : Tm G t := hdT d (.natrec i a (tlT (.var .z)))

theorem den_nthGT {t : Ty} (d : Tm G t) (a : Tm G (.list t)) (i : Tm G .nat) (r : Env G) :
    den (nthGT d a i) r = nthG (den d r) (den a r) (den i r) := rfl

theorem drop_tail {A : Type} : forall (i : Nat) (x : A) (l : List A),
    nrec (x :: l) (fun _ acc => lcase [] (fun _ tl => tl) acc) (i + 1) = nrec l (fun _ acc => lcase [] (fun _ tl => tl) acc) i
  | 0, _, _ => rfl
  | i + 1, x, l => congrArg (lcase [] (fun _ tl => tl)) (drop_tail i x l)

theorem nth_tail {A : Type} (d : A) (x : A) (l : List A) (i : Nat) : nthG d (x :: l) (i + 1) = nthG d l i :=
  congrArg (lcase d (fun x _ => x)) (drop_tail i x l)

/-- **window 4's per-layer tuple lists from the table, as a TL term.** -/
def vecsT (ST : Tm G (.list vTy)) (Gt : Tm G (.list glTy)) : Tm G (.list vTy) :=
  mapGT (nthGT .nil (ren ST (wk1 glTy)) (.fst (.snd (.var .z)))) Gt

theorem vecs_aux (ST : List (List (List (List Nat)))) : forall Gl : List (List LG × Nat × Nat × Nat),
    mapL (fun x : Ty.D glTy => nthG ([] : List (List (List Nat))) ST x.2.1) (Gl.map encGL) =
      LibAccMixedField.vecsOf (nthG [] ST) Gl
  | [] => rfl
  | (_, _, _, _) :: Gl => congrArg (List.cons _) (vecs_aux ST Gl)

theorem den_vecsT (ST : Tm G (.list vTy)) (Gt : Tm G (.list glTy)) (r : Env G)
    (Gl : List (List LG × Nat × Nat × Nat)) (hG : den Gt r = Gl.map encGL) :
    den (vecsT ST Gt) r = LibAccMixedField.vecsOf (nthG [] (den ST r)) Gl := by
  refine (den_mapGT _ Gt r).trans ?_
  have hf : forall x : Ty.D glTy, den (nthGT (G := glTy :: G) (t := vTy) .nil (ren ST (wk1 glTy)) (.fst (.snd (.var .z)))) (Env.cons x r) =
      nthG ([] : List (List (List Nat))) (den ST r) x.2.1 := fun x =>
    congrArg (fun l => nthG ([] : List (List (List Nat))) l x.2.1) (den_wk1 glTy ST r x)
  have hm : forall l : List (Ty.D glTy), mapL (fun x => den (nthGT (G := glTy :: G) (t := vTy) .nil (ren ST (wk1 glTy)) (.fst (.snd (.var .z)))) (Env.cons x r)) l =
      mapL (fun x : Ty.D glTy => nthG ([] : List (List (List Nat))) (den ST r) x.2.1) l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      show _ :: _ = _ :: _
      exact congr (congrArg List.cons (hf x)) ih
  refine (hm (den Gt r)).trans ?_
  rw [hG]
  exact vecs_aux (den ST r) Gl

end Found.Pnp3310

#print axioms Found.Pnp3310.den_nthGT
#print axioms Found.Pnp3310.drop_tail
#print axioms Found.Pnp3310.nth_tail
#print axioms Found.Pnp3310.vecs_aux
#print axioms Found.Pnp3310.den_vecsT
