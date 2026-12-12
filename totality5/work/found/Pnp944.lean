/-
  T330 piece 944. found/Pnp944 -- the gate-bit step of the circuit machine, computed (route (a)-3,
  CVP in P_RM, step 7: the step gpN of Pnp932 on the packed state of Pnp938 is a computed map built
  from the branch of Pnp941).

  mk3 ab z puts the two mode bits ab before the value bit of the packed state z. GP z branches on
  the code: an empty code goes to mode gp unchanged, a code starting with false to mode dn, a code
  starting with true to mode rd with the gate frame pushed. On a packed state in mode gp,
  GP z is the packed result of gpN (gp_val); GP is computed on packed states (cf_GP).
    * mk3, GP; cf_mk3, cf_tlC, gp_val, cf_GP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp938
import found.Pnp941

namespace Found.Pnp944

open Found.Pnp23 (tr)
open Found.Owf9 (tl)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_ext)
open Found.Owf274 (cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2 cf_tl2)
open Found.Pnp271 (cf_const)
open Found.Pnp932 (gpN)
open Found.Pnp938 (encZ ZP gX gH gC gK gV gX_val gH_val gC_val gK_val gV_val cf_gX cf_gH cf_gC cf_gK cf_gV cf_pack)
open Found.Pnp941 (br3 cf_br3)

def mk3 (ab : List Bool) (z : List Bool) : List Bool := ab ++ tk 1 (dp 2 (gH z))

theorem cf_mk3 (ab : List Bool) : CompF ZP (mk3 ab) :=
  cf_app2 ZP _ _ (cf_const ZP ab)
    (cf_tk2 ZP (fun _ => tr 1) _ (cf_const ZP (tr 1))
      (cf_dp2 ZP (fun _ => tr 2) gH (cf_const ZP (tr 2)) cf_gH (fun _ => 2) (fun _ _ => rfl)) (fun _ => 1) (fun _ _ => rfl))

theorem cf_tlC : CompF ZP (fun z => tl (gC z)) := cf_tl2 ZP gC cf_gC

def GP (z : List Bool) : List Bool :=
  br3 (gC z)
    (encZ (gX z) (mk3 [true, true] z, tl (gC z), gK z, gV z))
    (encZ (gX z) (mk3 [false, false] z, tl (gC z), [true, false, true] ++ gK z, gV z))
    (encZ (gX z) (mk3 [true, false] z, gC z, gK z, gV z))

theorem gp_val (xl : List Bool) (v : Bool) (c kb vs : List Bool) :
    GP (encZ xl ([true, false, v], c, kb, vs)) = encZ xl (gpN v kb vs c) := by
  show br3 (gC (encZ xl ([true, false, v], c, kb, vs)))
    (encZ (gX (encZ xl ([true, false, v], c, kb, vs)))
      ([true, true] ++ tk 1 (dp 2 (gH (encZ xl ([true, false, v], c, kb, vs)))),
        tl (gC (encZ xl ([true, false, v], c, kb, vs))), gK (encZ xl ([true, false, v], c, kb, vs)),
        gV (encZ xl ([true, false, v], c, kb, vs))))
    (encZ (gX (encZ xl ([true, false, v], c, kb, vs)))
      ([false, false] ++ tk 1 (dp 2 (gH (encZ xl ([true, false, v], c, kb, vs)))),
        tl (gC (encZ xl ([true, false, v], c, kb, vs))),
        [true, false, true] ++ gK (encZ xl ([true, false, v], c, kb, vs)),
        gV (encZ xl ([true, false, v], c, kb, vs))))
    (encZ (gX (encZ xl ([true, false, v], c, kb, vs)))
      ([true, false] ++ tk 1 (dp 2 (gH (encZ xl ([true, false, v], c, kb, vs)))),
        gC (encZ xl ([true, false, v], c, kb, vs)), gK (encZ xl ([true, false, v], c, kb, vs)),
        gV (encZ xl ([true, false, v], c, kb, vs)))) = _
  rw [gX_val, gH_val, gC_val, gK_val, gV_val]
  cases c with
  | nil => rfl
  | cons a r =>
    cases a with
    | false => rfl
    | true => rfl

theorem cf_GP : CompF ZP GP :=
  cf_br3 ZP gC _ _ _ cf_gC
    (cf_pack ZP gX (mk3 [true, true]) (fun z => tl (gC z)) gK gV cf_gX (cf_mk3 _) cf_tlC cf_gK cf_gV)
    (cf_pack ZP gX (mk3 [false, false]) (fun z => tl (gC z)) (fun z => [true, false, true] ++ gK z) gV cf_gX
      (cf_mk3 _) cf_tlC (cf_app2 ZP _ _ (cf_const ZP _) cf_gK) cf_gV)
    (cf_pack ZP gX (mk3 [true, false]) gC gK gV cf_gX (cf_mk3 _) cf_gC cf_gK cf_gV)

end Found.Pnp944

#print axioms Found.Pnp944.cf_mk3
#print axioms Found.Pnp944.cf_tlC
#print axioms Found.Pnp944.gp_val
#print axioms Found.Pnp944.cf_GP
