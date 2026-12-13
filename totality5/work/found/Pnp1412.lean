/-
  T330 piece 1412. found/Pnp1412 -- completeness of the zero-tolerant comparisons (route (a)-2, step
  (viii), PNP_MAP note 91 progress 80): an honest field read in a fixed width is the honest list followed
  by zero bits. allF_zB: zero bits pass allF. sufz_comp: sufzB l (l ++ d :: zB j) (d :: r) holds;
  zsz_comp: zszB l (zB |l| ++ d :: zB j) (d :: r) holds; pwz_comp: pwzB l (zB |l| ++ true :: zB j)
  holds. So the checks of Pnp1403 accept the honest witness whatever the padding).

  allF_zB, lastZ_comp, sufz_comp, zsz_comp, pwz_comp.
    * sufz_comp, zsz_comp, pwz_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1411

namespace Found.Pnp1412

open Found.Pnp1352 (zB)
open Found.Pnp1354 (allF)
open Found.Pnp1403 (lastZ sufzB zszB pwzB)

theorem allF_zB : forall (j : Nat), allF (zB j) = true
  | 0 => rfl
  | j + 1 => allF_zB j

theorem lastZ_comp (d : Bool) (j : Nat) : lastZ d (d :: zB j) = true := by
  cases d with
  | false => exact allF_zB j
  | true => exact allF_zB j

theorem sufz_comp (d : Bool) (r : List Bool) (j : Nat) : forall (l : List Bool), sufzB l (l ++ d :: zB j) (d :: r) = true
  | [] => lastZ_comp d j
  | false :: l => sufz_comp d r j l
  | true :: l => sufz_comp d r j l

theorem zsz_comp (d : Bool) (r : List Bool) (j : Nat) : forall (l : List Bool),
    zszB l (zB l.length ++ d :: zB j) (d :: r) = true
  | [] => lastZ_comp d j
  | _ :: l => zsz_comp d r j l

theorem pwz_comp (j : Nat) : forall (l : List Bool), pwzB l (zB l.length ++ true :: zB j) = true
  | [] => lastZ_comp true j
  | _ :: l => pwz_comp j l

end Found.Pnp1412

#print axioms Found.Pnp1412.allF_zB
#print axioms Found.Pnp1412.lastZ_comp
#print axioms Found.Pnp1412.sufz_comp
#print axioms Found.Pnp1412.zsz_comp
#print axioms Found.Pnp1412.pwz_comp
