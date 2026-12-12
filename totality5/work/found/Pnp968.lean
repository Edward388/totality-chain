/-
  T330 piece 968. found/Pnp968 -- circuit value in P_RM (route (a)-3, CVP in P_RM, step 15: the
  language cvpZ reads a pair z = enc xl d, splits d into a unary output wire o and a code r, runs
  the circuit machine of Pnp959 for 3 |z| + 1 steps and outputs the bit outB of Pnp962. On
  enc xl (encD C o) it is the value of wire o of the circuit C on the input bits xl (cvp_enc), and
  the map z |-> [cvpZ z] is computed on every string (cf_cvp); so by Pnp260 and Owf444 the
  language is decided by a register program in polynomial time).

    * cvpZ; unE_len, readUn_le, readUn_unA, len_unA, and_br3, cvp_enc, sET_le, tr3, cf_cvp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp962
import found.Pnp965
import found.Pnp941
import found.Pnp935
import found.Pnp240
import found.Pnp242
import found.Owf337

namespace Found.Pnp968

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE unE cf_comp cf_ext cf_id)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_app2)
open Found.Pnp238 (readUn)
open Found.Pnp240 (cf_ru1 cf_ru2)
open Found.Pnp258 (tr_add)
open Found.Pnp261 (fET fET_enc fET_val cf_fET)
open Found.Pnp271 (cf_const)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp760 (unA encCa encD)
open Found.Pnp932 (itN)
open Found.Pnp938 (encZ ZP gH gV gH_val gV_val cf_gH cf_gV)
open Found.Pnp941 (br3 cf_br3)
open Found.Pnp935 (cf_rdW)
open Found.Pnp953 (NX it_val)
open Found.Pnp959 (st0 cf_run)
open Found.Pnp962 (outB cstC_len cvp_val)
open Found.Pnp965 (sET sET_enc cf_sET)

def cvpZ (z : List Bool) : Bool :=
  outB (readUn (sET z)).1 (itN (fET z) (3 * z.length + 1) (st0 (readUn (sET z)).2))

theorem unE_len : forall z : List Bool, (unE z).1.length <= z.length
  | [] => Nat.le_refl _
  | [_] => Nat.zero_le _
  | true :: _ :: r => Nat.zero_le _
  | false :: _ :: r => by
    show (unE r).1.length + 1 <= r.length + 1 + 1
    exact Nat.le_succ_of_le (Nat.succ_le_succ (unE_len r))

theorem readUn_le : forall z : List Bool, (readUn z).2.length <= z.length
  | [] => Nat.le_refl _
  | false :: _ => Nat.le_succ _
  | true :: l => Nat.le_succ_of_le (readUn_le l)

theorem readUn_unA (r : List Bool) : forall o : Nat, readUn (unA o r) = (o, r)
  | 0 => rfl
  | o + 1 => by
    show ((readUn (unA o r)).1 + 1, (readUn (unA o r)).2) = (o + 1, r)
    rw [readUn_unA r o]

theorem len_unA (r : List Bool) : forall o : Nat, r.length <= (unA o r).length
  | 0 => Nat.le_succ _
  | o + 1 => Nat.le_succ_of_le (len_unA r o)

theorem and_br3 (a b : Bool) : [a && b] = br3 [a] [false] [b] [] := by
  cases a <;> rfl

theorem cvp_enc (xl : List Bool) (C : Circ) (o : Nat) :
    cvpZ (enc xl (encD C o)) = rdW (evalC (rdW xl) C) o := by
  show outB (readUn (sET (enc xl (encD C o)))).1 (itN (fET (enc xl (encD C o))) (3 * (enc xl (encD C o)).length + 1)
    (st0 (readUn (sET (enc xl (encD C o)))).2)) = _
  rw [sET_enc, fET_enc]
  show outB (readUn (unA o (encCa C []))).1 (itN xl (3 * (enc xl (encD C o)).length + 1)
    (st0 (readUn (unA o (encCa C []))).2)) = _
  rw [readUn_unA]
  refine cvp_val xl C o _ (Nat.le_trans (cstC_len C []) ?_)
  have l1 : (encCa C []).length <= (enc xl (encD C o)).length :=
    Nat.le_trans (len_unA (encCa C []) o) (Found.Pnp242.len_enc xl (encD C o))
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 l1) 1

theorem sET_le (z : List Bool) : (sET z).length <= z.length := Found.Owf337.dp_le _ z

theorem tr3 (a : Nat) : tr a ++ tr a ++ tr a ++ tr 1 = tr (3 * a + 1) := by
  rw [tr_add, tr_add, tr_add]
  exact congrArg tr (by lib_nat)

theorem cf_cvp : CompF (fun _ => True) (fun z => [cvpZ z]) := by
  have cO : CompF (fun _ => True) (fun z => tr (readUn (sET z)).1) :=
    cf_comp (fun _ => True) (fun _ => True) sET _ cf_sET (cf_ru1 _) (fun _ _ => True.intro)
  have cR : CompF (fun _ => True) (fun z => (readUn (sET z)).2) :=
    cf_comp (fun _ => True) (fun _ => True) sET _ cf_sET (cf_ru2 _) (fun _ _ => True.intro)
  have cL := cf_len (fun _ => True)
  have cJ : CompF (fun _ => True) (fun z => tr (3 * z.length + 1)) :=
    cf_ext _ _ _ (cf_app2 _ _ _ (cf_app2 _ _ _ (cf_app2 _ _ _ cL cL) cL) (cf_const _ (tr 1)))
      (fun z _ => (tr3 z.length).symm)
  have cRun : CompF (fun _ => True) (fun z => iterL NX (3 * z.length + 1) (encZ (fET z) (st0 (readUn (sET z)).2))) :=
    cf_run (fun _ => True) fET (fun z => (readUn (sET z)).2) (fun z => 3 * z.length + 1)
      (.add (.mul (.c 3) .x) (.c 1)) cf_fET cR cJ
      (fun z _ => by rw [fET_val]; exact unE_len z)
      (fun z _ => Nat.le_trans (readUn_le _) (sET_le z)) (fun _ _ => Nat.le_refl _)
  have hZ : forall z, True -> ZP (iterL NX (3 * z.length + 1) (encZ (fET z) (st0 (readUn (sET z)).2))) :=
    fun z _ => ⟨fET z, _, it_val _ _ _⟩
  have cH := cf_comp (fun _ => True) ZP _ gH cRun cf_gH hZ
  have cV := cf_comp (fun _ => True) ZP _ gV cRun cf_gV hZ
  have b0 := cf_rdW (fun _ => True) _ (fun _ => tr 0) (fun _ => 0) cH (cf_const _ (tr 0)) (fun _ _ => rfl)
  have b1 := cf_rdW (fun _ => True) _ (fun _ => tr 1) (fun _ => 1) cH (cf_const _ (tr 1)) (fun _ _ => rfl)
  have bo := cf_rdW (fun _ => True) _ _ (fun z => (readUn (sET z)).1) cV cO (fun _ _ => rfl)
  have c2 := cf_ext _ _ _ (cf_br3 _ _ _ _ _ b1 (cf_const _ [false]) bo (cf_const _ []))
    (fun z _ => and_br3 _ _)
  have c3 := cf_ext _ _ _ (cf_br3 _ _ _ _ _ b0 (cf_const _ [false]) c2 (cf_const _ []))
    (fun z _ => and_br3 _ _)
  refine cf_ext _ _ _ c3 (fun z _ => ?_)
  show [cvpZ z] = [rdW (gH _) 0 && (rdW (gH _) 1 && rdW (gV _) _)]
  rw [it_val, gH_val, gV_val]
  rfl

end Found.Pnp968

#print axioms Found.Pnp968.unE_len
#print axioms Found.Pnp968.readUn_le
#print axioms Found.Pnp968.readUn_unA
#print axioms Found.Pnp968.len_unA
#print axioms Found.Pnp968.and_br3
#print axioms Found.Pnp968.cvp_enc
#print axioms Found.Pnp968.sET_le
#print axioms Found.Pnp968.tr3
#print axioms Found.Pnp968.cf_cvp
