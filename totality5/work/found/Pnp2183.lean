/-
  T330 piece 2183. found/Pnp2183 -- reading a table entry (4th cell, hNo step H3: lk T a b of the
  advice-bit checker reads entry b of row a of an addition or multiplication table of the field).

  In the input of the advice-bit language a table with N rows of N entries sits as a chain of items:
  its row count, then for each row its length and its entries, all numbers in unary. Entry b of row a
  is then the field c0 + a(N+1) + 1 + b after the start c0 of the table, and its value is the length
  of that field (lkAt). With a, b, N given as unary strings computed from the input, lkAt is computed
  (cf_lkAt); the constant offsets are computed (cf_trC).
    * cf_trC, lkAt, cf_lkAt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2182
import found.Pnp267
import found.Pnp1023

namespace Found.Pnp2183

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp261 (fET)
open Found.Pnp2181 (sEkT)
open Found.Pnp267 (cf_add)

theorem cf_trC (P : List Bool -> Prop) : forall c : Nat, CompF P (fun _ => tr c)
  | 0 => Found.Owf222.cf_nil P
  | c + 1 => cf_add P (fun _ => c) (fun _ => 1) (cf_trC P c) (Found.Owf274.cf_one P)

/-- Entry b of row a of the table that starts at field c0 of u, with N entries in each row. -/
def lkAt (c0 N a b : Nat) (u : List Bool) : Nat := (fET (sEkT (c0 + a * (N + 1) + 1 + b) u)).length

theorem cf_lkAt (R : List Bool -> Prop) (c0 : Nat) (u : List Bool -> List Bool) (N a b : List Bool -> Nat)
    (cu : CompF R u) (cN : CompF R (fun z => tr (N z))) (ca : CompF R (fun z => tr (a z)))
    (cb : CompF R (fun z => tr (b z))) (B : PE) (hb : forall z, R z -> (u z).length <= pe B z.length) :
    CompF R (fun z => tr (lkAt c0 (N z) (a z) (b z) (u z))) := by
  have cN1 : CompF R (fun z => tr (N z + 1)) := cf_add R N (fun _ => 1) cN (Found.Owf274.cf_one R)
  have cM : CompF R (fun z => tr (a z * (N z + 1))) :=
    Found.Owf274.cf_mul2 R (fun z => tr (N z + 1)) (fun z => tr (a z)) cN1 ca (fun z => N z + 1) a
      (fun _ _ => rfl) (fun _ _ => rfl)
  have c1 : CompF R (fun z => tr (c0 + a z * (N z + 1))) := cf_add R (fun _ => c0) _ (cf_trC R c0) cM
  have c2 : CompF R (fun z => tr (c0 + a z * (N z + 1) + 1)) := cf_add R _ (fun _ => 1) c1 (Found.Owf274.cf_one R)
  have c3 : CompF R (fun z => tr (c0 + a z * (N z + 1) + 1 + b z)) := cf_add R _ b c2 cb
  have cF := Found.Pnp2182.cf_fldV R u _ (fun z => c0 + a z * (N z + 1) + 1 + b z) cu c3 (fun _ _ => rfl) B hb
  exact Found.Pnp1023.cf_lenOf R _ cF

end Found.Pnp2183

#print axioms Found.Pnp2183.cf_trC
#print axioms Found.Pnp2183.lkAt
#print axioms Found.Pnp2183.cf_lkAt
