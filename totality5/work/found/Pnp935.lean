/-
  T330 piece 935. found/Pnp935 -- reading one bit is computed (route (a)-3, CVP in P_RM, step 4: the
  stack machine on bits reads input bit i and wire value w; both are rdW of a list at a unary
  index, and rdW is false past the end).

  hdB l is the first bit of l (false on []); rdW l i = hdB (dp i l) (rdW_dp). bitOf l =
  tk 1 (tr (lead (tk 1 l)) ++ [false]) is [hdB l] (bitOf_eq) and is computed from l (cf_bitOf); so
  [rdW (A z) (n z)] is computed when A z and the unary tr (n z) are (cf_rdW).
    * hdB, bitOf; rdW_dp, bitOf_eq, cf_bitOf, cf_rdW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp271
import found.Pnp241
import found.Pnp679

namespace Found.Pnp935

open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_ext cf_comp)
open Found.Owf274 (cf_one cf_app2)
open Found.Owf275 (cf_dp2 cf_tk2)
open Found.Owf308 (lead cf_lead)
open Found.Pnp271 (cf_const)
open Found.Pnp679 (rdW)

def hdB : List Bool -> Bool
  | [] => false
  | b :: _ => b

theorem rdW_dp : forall (l : List Bool) (i : Nat), rdW l i = hdB (dp i l)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => rdW_dp l i

def bitOf (l : List Bool) : List Bool := tk 1 (tr (lead (tk 1 l)) ++ [false])

theorem bitOf_eq : forall l : List Bool, bitOf l = [hdB l]
  | [] => rfl
  | [false] => rfl
  | false :: _ :: _ => rfl
  | [true] => rfl
  | true :: _ :: _ => rfl

theorem cf_bitOf (P : List Bool -> Prop) (A : List Bool -> List Bool) (cA : CompF P A) :
    CompF P (fun z => bitOf (A z)) := by
  have c1 : CompF P (fun z => tk 1 (A z)) := cf_tk2 P (fun _ => tr 1) A (cf_one P) cA (fun _ => 1) (fun _ _ => rfl)
  have c2 : CompF P (fun z => tr (lead (tk 1 (A z)))) :=
    cf_comp P (fun _ => True) _ (fun y => tr (lead y)) c1 (cf_lead _) (fun _ _ => True.intro)
  have c3 : CompF P (fun z => tr (lead (tk 1 (A z))) ++ [false]) := cf_app2 P _ _ c2 (cf_const P [false])
  exact cf_tk2 P (fun _ => tr 1) _ (cf_one P) c3 (fun _ => 1) (fun _ _ => rfl)

theorem cf_rdW (P : List Bool -> Prop) (A N : List Bool -> List Bool) (n : List Bool -> Nat) (cA : CompF P A)
    (cN : CompF P N) (hN : forall z, P z -> N z = tr (n z)) : CompF P (fun z => [rdW (A z) (n z)]) := by
  have c1 : CompF P (fun z => dp (n z) (A z)) := cf_dp2 P N A cN cA n hN
  exact cf_ext P _ _ (cf_bitOf P _ c1) (fun z _ => by
    show [rdW (A z) (n z)] = bitOf (dp (n z) (A z))
    rw [bitOf_eq, rdW_dp])

end Found.Pnp935

#print axioms Found.Pnp935.rdW_dp
#print axioms Found.Pnp935.bitOf_eq
#print axioms Found.Pnp935.cf_bitOf
#print axioms Found.Pnp935.cf_rdW
