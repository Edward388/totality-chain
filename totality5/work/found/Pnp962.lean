/-
  T330 piece 962. found/Pnp962 -- the output of the circuit machine (route (a)-3, CVP in P_RM,
  step 13: the start state st0 of Pnp959 is the bit form of the start state of cvpS (Pnp929); the
  number of steps is at most 3 |code| + 1; after that many steps the output bit outB, read from
  the packed bits, is the value of the output wire of the circuit).

  st0_enc: st0 c = encT of the gp start state. cstC_len: cstC C <= 3 |encCa C r| + 1. outB o t
  is true when both mode bits are true and the wire string has a true bit at o. cvp_val: after
  n >= cstC C steps from st0 (encCa C []) on input bits xl, outB o gives rdW (evalC (rdW xl) C) o.
    * outB; st0_enc, nodes_size, ar5, cstC_len, cvp_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp959
import found.Pnp932

namespace Found.Pnp962

open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp760 (encFa encCa sizeF len_encFa)
open Found.Pnp772 (nodesF)
open Found.Pnp926 (Md St itS cst cst_le)
open Found.Pnp929 (cstC run_circ itS_mono)
open Found.Pnp932 (T4 encT itN itN_ok)
open Found.Pnp959 (st0)

theorem st0_enc (c : List Bool) : st0 c = encT ⟨.gp, false, c, [], []⟩ := rfl

def outB (o : Nat) (t : T4) : Bool := rdW t.1 0 && (rdW t.1 1 && rdW t.2.2.2 o)

theorem nodes_size : forall f : Found.Pnp314.FmV (Sum Nat Nat), nodesF f = sizeF f
  | .var _ => rfl
  | .cst _ => rfl
  | .neg f => by
    show nodesF f + 1 = sizeF f + 1
    rw [nodes_size f]
  | .and f g => by
    show nodesF f + nodesF g + 1 = sizeF f + sizeF g + 1
    rw [nodes_size f, nodes_size g]
  | .or f g => by
    show nodesF f + nodesF g + 1 = sizeF f + sizeF g + 1
    rw [nodes_size f, nodes_size g]

theorem ar5 (a s L : Nat) (h1 : a <= 3 * s) : a + 2 + (3 * L + 1) <= 3 * (L + s + 1) + 1 := by
  have e : 3 * (L + s + 1) + 1 = 3 * s + 2 + (3 * L + 1) + 1 := by lib_nat
  rw [e]
  exact Nat.le_succ_of_le (Nat.add_le_add_right (Nat.add_le_add_right h1 2) _)

theorem cstC_len : forall (C : Circ) (r : List Bool), cstC C <= 3 * (encCa C r).length + 1
  | [], r => by
    show 1 <= 3 * (r.length + 1) + 1
    exact Nat.le_add_left 1 _
  | g :: C, r => by
    show cst g + 2 + cstC C <= 3 * ((encFa g (encCa C r)).length + 1) + 1
    have h1 := cstC_len C r
    have h2 := len_encFa g (encCa C r)
    have h3 : cst g <= 3 * sizeF g := by rw [← nodes_size]; exact cst_le g
    have s := ar5 (cst g) (sizeF g) (encCa C r).length h3
    refine Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_trans s ?_)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.add_le_add_right h2 1)) 1

theorem cvp_val (xl : List Bool) (C : Circ) (o n : Nat) (hn : cstC C <= n) :
    outB o (itN xl n (st0 (encCa C []))) = rdW (evalC (rdW xl) C) o := by
  obtain ⟨v', h⟩ := run_circ (rdW xl) C [] false [] []
  obtain ⟨m, hm⟩ := Found.Pnp765.le_ex _ _ hn
  have h2 := itS_mono (rdW xl) _ m _ v' [] [] _ h
  rw [← hm] at h2
  rw [st0_enc, itN_ok xl n _ _ h2]
  rfl

end Found.Pnp962

#print axioms Found.Pnp962.st0_enc
#print axioms Found.Pnp962.nodes_size
#print axioms Found.Pnp962.ar5
#print axioms Found.Pnp962.cstC_len
#print axioms Found.Pnp962.cvp_val
