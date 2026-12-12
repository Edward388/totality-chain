/-
  T330 piece 947. found/Pnp947 -- the return step of the circuit machine, computed (route (a)-3,
  CVP in P_RM, step 8: the step rtN of Pnp932 on the packed state is a tree of branches on the
  three top frame bits, built from Pnp941).

  vL z is the value bit of the packed state z as a one-bit list, notL negates a one-bit list. RT z
  branches on the first three bits of the frame stack; a stack shorter than three bits leaves z as
  it is. On a packed state in mode rt, RT z is the packed result of rtN (rt_val); RT is computed on
  packed states (cf_RT).
    * vL, notL, k3, RT; cf_vL, cf_notL, cf_k3, rt_val, cf_tK1, cf_tK2, cf_RT.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp944

namespace Found.Pnp947

open Found.Pnp23 (tr)
open Found.Owf9 (tl)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_ext cf_id cf_comp)
open Found.Owf274 (cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2 cf_tl2)
open Found.Pnp271 (cf_const)
open Found.Pnp932 (rtN)
open Found.Pnp938 (encZ ZP gX gH gC gK gV gX_val gH_val gC_val gK_val gV_val cf_gX cf_gH cf_gC cf_gK cf_gV cf_pack)
open Found.Pnp941 (br3 cf_br3)
open Found.Pnp944 (mk3 cf_mk3)

def vL (z : List Bool) : List Bool := tk 1 (dp 2 (gH z))
def notL (l : List Bool) : List Bool := br3 l [true] [false] []
def k3 (z : List Bool) : List Bool := tl (tl (tl (gK z)))

theorem cf_vL : CompF ZP vL :=
  cf_tk2 ZP (fun _ => tr 1) _ (cf_const ZP (tr 1))
    (cf_dp2 ZP (fun _ => tr 2) gH (cf_const ZP (tr 2)) cf_gH (fun _ => 2) (fun _ _ => rfl)) (fun _ => 1) (fun _ _ => rfl)

theorem cf_notL : CompF ZP (fun z => notL (vL z)) :=
  cf_br3 ZP vL _ _ _ cf_vL (cf_const ZP _) (cf_const ZP _) (cf_const ZP _)


def RT (z : List Bool) : List Bool :=
  br3 (gK z)
    (br3 (tl (gK z))
      (br3 (tl (tl (gK z)))
        (encZ (gX z) ([false, true] ++ notL (vL z), gC z, k3 z, gV z))
        (encZ (gX z) (mk3 [false, false] z, gC z, [false, true] ++ vL z ++ k3 z, gV z)) z)
      (br3 (tl (tl (gK z)))
        (encZ (gX z) ([false, true, false], gC z, k3 z, gV z))
        (encZ (gX z) (mk3 [false, true] z, gC z, k3 z, gV z)) z) z)
    (br3 (tl (gK z))
      (br3 (tl (tl (gK z)))
        (encZ (gX z) (mk3 [false, false] z, gC z, [true, true] ++ vL z ++ k3 z, gV z))
        (encZ (gX z) (mk3 [true, false] z, gC z, k3 z, gV z ++ vL z)) z)
      (br3 (tl (tl (gK z)))
        (encZ (gX z) (mk3 [false, true] z, gC z, k3 z, gV z))
        (encZ (gX z) ([false, true, true], gC z, k3 z, gV z)) z) z) z

theorem rt_val (xl : List Bool) (v : Bool) (c vs kb : List Bool) :
    RT (encZ xl ([false, true, v], c, kb, vs)) = encZ xl (rtN v c vs kb) := by
  unfold RT k3 vL mk3
  rw [gX_val, gH_val, gC_val, gK_val, gV_val]
  cases kb with
  | nil => rfl
  | cons a r =>
    cases r with
    | nil => cases a <;> rfl
    | cons b r =>
      cases r with
      | nil => cases a <;> cases b <;> rfl
      | cons d r => cases a <;> cases b <;> cases d <;> cases v <;> rfl

theorem cf_tK1 : CompF ZP (fun z => tl (gK z)) := cf_tl2 ZP gK cf_gK
theorem cf_tK2 : CompF ZP (fun z => tl (tl (gK z))) := cf_tl2 ZP _ cf_tK1
theorem cf_k3 : CompF ZP k3 := cf_tl2 ZP _ cf_tK2

theorem cf_RT : CompF ZP RT := by
  have cZ : CompF ZP (fun z => z) := cf_id ZP
  have c1 := cf_pack ZP gX (fun z => [false, true] ++ notL (vL z)) gC k3 gV cf_gX
    (cf_app2 ZP _ _ (cf_const ZP _) cf_notL) cf_gC cf_k3 cf_gV
  have c2 := cf_pack ZP gX (mk3 [false, false]) gC (fun z => [false, true] ++ vL z ++ k3 z) gV cf_gX
    (cf_mk3 _) cf_gC (cf_app2 ZP _ _ (cf_app2 ZP _ _ (cf_const ZP _) cf_vL) cf_k3) cf_gV
  have c3 := cf_pack ZP gX (fun _ => [false, true, false]) gC k3 gV cf_gX (cf_const ZP _) cf_gC cf_k3 cf_gV
  have c4 := cf_pack ZP gX (mk3 [false, true]) gC k3 gV cf_gX (cf_mk3 _) cf_gC cf_k3 cf_gV
  have c5 := cf_pack ZP gX (mk3 [false, false]) gC (fun z => [true, true] ++ vL z ++ k3 z) gV cf_gX
    (cf_mk3 _) cf_gC (cf_app2 ZP _ _ (cf_app2 ZP _ _ (cf_const ZP _) cf_vL) cf_k3) cf_gV
  have c6 := cf_pack ZP gX (mk3 [true, false]) gC k3 (fun z => gV z ++ vL z) cf_gX (cf_mk3 _) cf_gC cf_k3
    (cf_app2 ZP _ _ cf_gV cf_vL)
  have c8 := cf_pack ZP gX (fun _ => [false, true, true]) gC k3 gV cf_gX (cf_const ZP _) cf_gC cf_k3 cf_gV
  exact cf_br3 ZP gK _ _ _ cf_gK
    (cf_br3 ZP _ _ _ _ cf_tK1 (cf_br3 ZP _ _ _ _ cf_tK2 c1 c2 cZ) (cf_br3 ZP _ _ _ _ cf_tK2 c3 c4 cZ) cZ)
    (cf_br3 ZP _ _ _ _ cf_tK1 (cf_br3 ZP _ _ _ _ cf_tK2 c5 c6 cZ) (cf_br3 ZP _ _ _ _ cf_tK2 c4 c8 cZ) cZ) cZ

end Found.Pnp947

#print axioms Found.Pnp947.cf_vL
#print axioms Found.Pnp947.cf_notL
#print axioms Found.Pnp947.cf_k3
#print axioms Found.Pnp947.rt_val
#print axioms Found.Pnp947.cf_tK1
#print axioms Found.Pnp947.cf_tK2
#print axioms Found.Pnp947.cf_RT
