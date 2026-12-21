/-
  T330 piece 2196. found/Pnp2196 -- the fields of the advice-bit input are computed (4th cell, hNo step H9:
  u = preT t N B ta tm i0 i1 tg K A bs ++ jb of totality4 lib/acc/AccLEncT, a chain of pairs).

  With D = N (N+1) fields per table, the fields of u are: t at 0, N at 1, B at 2, the addition table from
  field 3 (rows from 4), the multiplication table from 4 + D (rows from 5 + D), i0 at 5 + 2D, i1 at 6 + 2D,
  tg at 7 + 2D, K at 8 + 2D, the count |A| at 9 + 2D, the entries of A from 10 + 2D, bs after them, and jb
  is the rest. Each field and each rest is read at a computed place, so every one of them is computed from
  a computed u of polynomial length (cf_fT ... cf_fjb).
    * fT, fN, fB, dD, uAo, uMo, fi0, fi1, ftg, fK, fnA, faR, fbs, fjb, cf_rest, cf_fld, cf_len, cf_fT, cf_fN, cf_fB,
      cf_dD, cf_off, cf_uAo, cf_uMo, cf_fi0, cf_fi1, cf_ftg, cf_fK, cf_fnA, cf_faR, cf_fbs, cf_fjb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2195

namespace Found.Pnp2196

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono)
open Found.Pnp261 (fET)
open Found.Pnp2181 (sEkT fldT)
open Found.Pnp267 (cf_add)
open Found.Pnp2183 (cf_trC)

def fT (u : List Bool) : Nat := (fldT 0 u).length
def fN (u : List Bool) : Nat := (fldT 1 u).length
def fB (u : List Bool) : Nat := (fldT 2 u).length
def dD (u : List Bool) : Nat := fN u * (fN u + 1)
def uAo (u : List Bool) : List Bool := sEkT 4 u
def uMo (u : List Bool) : List Bool := sEkT (5 + dD u) u
def fi0 (u : List Bool) : Nat := (fET (sEkT (5 + dD u + dD u) u)).length
def fi1 (u : List Bool) : Nat := (fET (sEkT (6 + dD u + dD u) u)).length
def ftg (u : List Bool) : List Bool := fET (sEkT (7 + dD u + dD u) u)
def fK (u : List Bool) : Nat := (fET (sEkT (8 + dD u + dD u) u)).length
def fnA (u : List Bool) : Nat := (fET (sEkT (9 + dD u + dD u) u)).length
def faR (u : List Bool) : List Bool := sEkT (10 + dD u + dD u) u
def fbs (u : List Bool) : List Bool := fET (sEkT (10 + dD u + dD u + fnA u) u)
def fjb (u : List Bool) : List Bool := sEkT (11 + dD u + dD u + fnA u) u

theorem cf_rest (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) (k : List Bool -> Nat) (ck : CompF R (fun z => tr (k z))) :
    CompF R (fun z => sEkT (k z) (uf z)) :=
  Found.Pnp2182.cf_sEkV R uf _ k cu ck (fun _ _ => rfl) P hu

theorem cf_fld (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) (k : List Bool -> Nat) (ck : CompF R (fun z => tr (k z))) :
    CompF R (fun z => fET (sEkT (k z) (uf z))) :=
  Found.Pnp2182.cf_fldV R uf _ k cu ck (fun _ _ => rfl) P hu

theorem cf_len (R : List Bool -> Prop) (X : List Bool -> List Bool) (cX : CompF R X) : CompF R (fun z => tr (X z).length) :=
  Found.Pnp1023.cf_lenOf R X cX

theorem cf_fT (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => tr (fT (uf z))) :=
  cf_len R _ (cf_fld R uf cu P hu (fun _ => 0) (cf_trC R 0))

theorem cf_fN (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => tr (fN (uf z))) :=
  cf_len R _ (cf_fld R uf cu P hu (fun _ => 1) (cf_trC R 1))

theorem cf_fB (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => tr (fB (uf z))) :=
  cf_len R _ (cf_fld R uf cu P hu (fun _ => 2) (cf_trC R 2))

theorem cf_dD (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => tr (dD (uf z))) := by
  have cN := cf_fN R uf cu P hu
  have cN1 : CompF R (fun z => tr (fN (uf z) + 1)) := cf_add R _ (fun _ => 1) cN (Found.Owf274.cf_one R)
  exact Found.Owf274.cf_mul2 R _ _ cN1 cN (fun z => fN (uf z) + 1) (fun z => fN (uf z)) (fun _ _ => rfl) (fun _ _ => rfl)

theorem cf_off (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) (c : Nat) : CompF R (fun z => tr (c + dD (uf z) + dD (uf z))) :=
  cf_add R _ _ (cf_add R (fun _ => c) _ (cf_trC R c) (cf_dD R uf cu P hu)) (cf_dD R uf cu P hu)

theorem cf_uAo (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => uAo (uf z)) := cf_rest R uf cu P hu (fun _ => 4) (cf_trC R 4)

theorem cf_uMo (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => uMo (uf z)) :=
  cf_rest R uf cu P hu (fun z => 5 + dD (uf z)) (cf_add R (fun _ => 5) _ (cf_trC R 5) (cf_dD R uf cu P hu))

theorem cf_fi0 (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => tr (fi0 (uf z))) := cf_len R _ (cf_fld R uf cu P hu _ (cf_off R uf cu P hu 5))
theorem cf_fi1 (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => tr (fi1 (uf z))) := cf_len R _ (cf_fld R uf cu P hu _ (cf_off R uf cu P hu 6))
theorem cf_ftg (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => ftg (uf z)) := cf_fld R uf cu P hu _ (cf_off R uf cu P hu 7)
theorem cf_fK (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => tr (fK (uf z))) := cf_len R _ (cf_fld R uf cu P hu _ (cf_off R uf cu P hu 8))
theorem cf_fnA (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => tr (fnA (uf z))) := cf_len R _ (cf_fld R uf cu P hu _ (cf_off R uf cu P hu 9))
theorem cf_faR (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => faR (uf z)) := cf_rest R uf cu P hu _ (cf_off R uf cu P hu 10)

theorem cf_fbs (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => fbs (uf z)) :=
  cf_fld R uf cu P hu (fun z => 10 + dD (uf z) + dD (uf z) + fnA (uf z)) (cf_add R _ _ (cf_off R uf cu P hu 10) (cf_fnA R uf cu P hu))

theorem cf_fjb (R : List Bool -> Prop) (uf : List Bool -> List Bool) (cu : CompF R uf) (P : PE) (hu : forall z, R z -> (uf z).length <= pe P z.length) : CompF R (fun z => fjb (uf z)) :=
  cf_rest R uf cu P hu (fun z => 11 + dD (uf z) + dD (uf z) + fnA (uf z)) (cf_add R _ _ (cf_off R uf cu P hu 11) (cf_fnA R uf cu P hu))

end Found.Pnp2196

#print axioms Found.Pnp2196.fT
#print axioms Found.Pnp2196.fN
#print axioms Found.Pnp2196.fB
#print axioms Found.Pnp2196.dD
#print axioms Found.Pnp2196.uAo
#print axioms Found.Pnp2196.uMo
#print axioms Found.Pnp2196.fi0
#print axioms Found.Pnp2196.fi1
#print axioms Found.Pnp2196.ftg
#print axioms Found.Pnp2196.fK
#print axioms Found.Pnp2196.fnA
#print axioms Found.Pnp2196.faR
#print axioms Found.Pnp2196.fbs
#print axioms Found.Pnp2196.fjb
#print axioms Found.Pnp2196.cf_rest
#print axioms Found.Pnp2196.cf_fld
#print axioms Found.Pnp2196.cf_len
#print axioms Found.Pnp2196.cf_fT
#print axioms Found.Pnp2196.cf_fN
#print axioms Found.Pnp2196.cf_fB
#print axioms Found.Pnp2196.cf_dD
#print axioms Found.Pnp2196.cf_off
#print axioms Found.Pnp2196.cf_uAo
#print axioms Found.Pnp2196.cf_uMo
#print axioms Found.Pnp2196.cf_fi0
#print axioms Found.Pnp2196.cf_fi1
#print axioms Found.Pnp2196.cf_ftg
#print axioms Found.Pnp2196.cf_fK
#print axioms Found.Pnp2196.cf_fnA
#print axioms Found.Pnp2196.cf_faR
#print axioms Found.Pnp2196.cf_fbs
#print axioms Found.Pnp2196.cf_fjb
