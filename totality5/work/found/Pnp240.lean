/-
  T330 piece 240. found/Pnp240 -- reading a unary number is computed (route W, W3 step U2 (a):
  the universal interpreter reads the numbers of an instruction code with Pnp238.readUn).

  readUn z = (lead z, dp 1 (dp (lead z) z)): the number of leading ones, and the rest after
  the closing zero. Both parts are computed on every string (Owf219.CompF), from Owf308.cf_lead
  and Owf275.cf_dp2.
    * dp0, ru1, ru2: the two parts of readUn;
    * cf_ru1: z |-> 1^(readUn z).1;  cf_ru2: z |-> (readUn z).2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp238
import found.Owf310

namespace Found.Pnp240

open Found.Pnp23 (tr)
open Found.Owf37 (dp)
open Found.Owf219 (CompF cf_ext cf_id)
open Found.Owf275 (cf_dp2)
open Found.Owf274 (cf_one)
open Found.Owf308 (lead cf_lead)
open Found.Pnp238 (readUn)

theorem dp0 : forall l : List Bool, dp 0 l = l
  | [] => rfl
  | _ :: _ => rfl

theorem ru1 : forall z : List Bool, (readUn z).1 = lead z
  | [] => rfl
  | false :: _ => rfl
  | true :: l => congrArg (fun k => k + 1) (ru1 l)

theorem ru2 : forall z : List Bool, (readUn z).2 = dp 1 (dp (lead z) z)
  | [] => rfl
  | false :: l => (dp0 l).symm
  | true :: l => ru2 l

theorem cf_ru1 (P : List Bool -> Prop) : CompF P (fun z => tr (readUn z).1) :=
  cf_ext P _ _ (cf_lead P) (fun z _ => by rw [ru1 z])

theorem cf_ru2 (P : List Bool -> Prop) : CompF P (fun z => (readUn z).2) := by
  have c1 := cf_dp2 P (fun z => tr (lead z)) (fun z => z) (cf_lead P) (cf_id P) lead (fun _ _ => rfl)
  have c2 := cf_dp2 P (fun _ => tr 1) (fun z => dp (lead z) z) (cf_one P) c1 (fun _ => 1) (fun _ _ => rfl)
  exact cf_ext P _ _ c2 (fun z _ => ru2 z)

end Found.Pnp240

#print axioms Found.Pnp240.dp0
#print axioms Found.Pnp240.ru1
#print axioms Found.Pnp240.ru2
#print axioms Found.Pnp240.cf_ru1
#print axioms Found.Pnp240.cf_ru2
