/-
  T330 piece 2182. found/Pnp2182 -- reading a field whose place is computed (4th cell, hNo step H2/H3:
  a table entry lk T a b sits at a place that depends on the numbers a, b read from the input).

  The rest of a pair is never longer than the pair (len_unE2, len_sET), so k steps of sET from a string
  of polynomial length stay of polynomial length; with the number of steps read as a unary string,
  dropping that many pairs and reading the next field are computed (cf_sEkV, cf_fldV). The iteration is
  sEkT (sEk_iter).
    * len_unE2, len_sET, len_sEkT, sEk_iter, cf_sEkV, cf_fldV.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2181

namespace Found.Pnp2182

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF unE cf_comp)
open Found.Pnp261 (fET cf_fET)
open Found.Pnp2181 (sET sET_val cf_sET sEkT)

theorem len_unE2 : forall z : List Bool, (unE z).2.length <= z.length
  | [] => Nat.le_refl _
  | [_] => Nat.zero_le _
  | true :: _ :: _ => Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  | false :: _ :: r => Nat.le_trans (len_unE2 r) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))

theorem len_sET (z : List Bool) : (sET z).length <= z.length := by
  rw [sET_val]
  exact len_unE2 z

theorem len_sEkT : forall (k : Nat) (z : List Bool), (sEkT k z).length <= z.length
  | 0, _ => Nat.le_refl _
  | k + 1, z => Nat.le_trans (len_sEkT k (sET z)) (len_sET z)

theorem sEk_iter : forall (k : Nat) (z : List Bool), iterL sET k z = sEkT k z
  | 0, _ => rfl
  | k + 1, z => sEk_iter k (sET z)

theorem cf_sEkV (R : List Bool -> Prop) (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat)
    (hx0 : CompF R x0) (hj : CompF R jf) (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE)
    (hb : forall z, R z -> (x0 z).length <= pe B z.length) :
    CompF R (fun z => sEkT (jl z) (x0 z)) := by
  have c := Found.Owf229.cf_iterG R (fun _ => True) sET x0 jf jl cf_sET hx0 hj hjn B
    (fun z hz i _ => And.intro True.intro (by
      rw [sEk_iter]
      exact Nat.le_trans (len_sEkT i (x0 z)) (hb z hz)))
  exact Found.Owf219.cf_ext R _ _ c (fun z _ => (sEk_iter (jl z) (x0 z)).symm)

theorem cf_fldV (R : List Bool -> Prop) (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat)
    (hx0 : CompF R x0) (hj : CompF R jf) (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE)
    (hb : forall z, R z -> (x0 z).length <= pe B z.length) :
    CompF R (fun z => fET (sEkT (jl z) (x0 z))) :=
  cf_comp R (fun _ => True) _ fET (cf_sEkV R x0 jf jl hx0 hj hjn B hb) (Found.Owf219.cf_mono _ _ _ cf_fET (fun _ _ => True.intro))
    (fun _ _ => True.intro)

end Found.Pnp2182

#print axioms Found.Pnp2182.len_unE2
#print axioms Found.Pnp2182.len_sET
#print axioms Found.Pnp2182.len_sEkT
#print axioms Found.Pnp2182.sEk_iter
#print axioms Found.Pnp2182.cf_sEkV
#print axioms Found.Pnp2182.cf_fldV
