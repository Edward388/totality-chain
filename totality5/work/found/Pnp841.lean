/-
  T330 piece 841. found/Pnp841 -- skipping a unary field of an input string (route (a)-2, route
  R1: the simulator walks the program string encP p, whose numbers are unary fields unA a, to fetch
  the instruction at the current pc).

  The bits of pre ++ unA a rest at |pre| + e are 1 for e < a and 0 at e = a (bitAt_unA_one,
  bitAt_unA_zero). FieldAt: the count-ones loop of Pnp810 at o (exit o + 10) and one INC block at
  o + 10 (exit o + 17). If string k is pre ++ unA a rest and the position register holds |pre|, the
  run reaches o + 17 with the position at |pre| + a + 1, a ones pushed on c, t empty and the other
  registers kept; steps plus 6 ones (y i) are at most 12 a + 10 + 6 ones (x i) (field_run).
    * FieldAt; unA_one, unA_zero, bitAt_unA_one, bitAt_unA_zero, field_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp820
import found.Pnp822
import found.Pnp796
import found.Pnp834
import found.Pnp805

namespace Found.Pnp841

open Found.Pnp774 (IIns binV strAt bitAt)
open Found.Pnp760 (unA)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp804 (IIncChain)
open Found.Pnp810 (CntAt trs)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp820 (cnt_runA)
open Found.Pnp796 (bitAt_app_r)

structure FieldAt (q : List IIns) (o k i c t : Nat) : Prop where
  cnt : CntAt q o k i c t (o + 10)
  inc : IIncChain q (o + 10) i t 1

theorem unA_one (rest : List Bool) : forall (a e : Nat), e < a -> bitAt (unA a rest) e = some true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, e + 1, h => unA_one rest a e (Nat.lt_of_succ_lt_succ h)

theorem unA_zero (rest : List Bool) : forall a : Nat, bitAt (unA a rest) a = some false
  | 0 => rfl
  | a + 1 => unA_zero rest a

theorem bitAt_unA_one (pre rest : List Bool) (a e : Nat) (h : e < a) :
    bitAt (pre ++ unA a rest) (pre.length + e) = some true := by
  rw [bitAt_app_r]; exact unA_one rest a e h

theorem bitAt_unA_zero (pre rest : List Bool) (a : Nat) : bitAt (pre ++ unA a rest) (pre.length + a) = some false := by
  rw [bitAt_app_r]; exact unA_zero rest a

theorem field_run (xs : List (List Bool)) (q : List IIns) (o k i c t : Nat) (h : FieldAt q o k i c t)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (pre rest : List Bool) (a : Nat) (hk : nthS xs k = some (pre ++ unA a rest))
    (x : Nat -> List Bool) (hx : binV (x i) = pre.length) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 12 * a + 10 + 6 * ones (x i) /\
      IRuns xs q N o x (o + 17) y /\ binV (y i) = pre.length + a + 1 /\ y c = trs a ++ x c /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r := by
  have hb : forall e, e < a -> strAt xs k (pre.length + 0 + e) = some true := fun e he => by
    rw [strAt_nthS xs k _ hk, Nat.add_zero]; exact bitAt_unA_one pre rest a e he
  have hf : strAt xs k (pre.length + 0 + a) = some false := by
    rw [strAt_nthS xs k _ hk, Nat.add_zero]; exact bitAt_unA_zero pre rest a
  obtain ⟨N1, y1, b1, R1, i1, c1, t1, k1⟩ :=
    cnt_runA xs q o k i c t (o + 10) h.cnt hic htc hit pre.length a 0 x (by rw [Nat.add_zero]; exact hx) ht hb hf
  obtain ⟨N2, y, b2, R2, i2, t2, k2⟩ := iinc_chainA xs q i t hit 1 (o + 10) (y1 i) y1 h.inc rfl t1
  have e17 : o + 10 + 7 * 1 = o + 17 := rfl
  rw [e17] at R2
  refine ⟨N1 + N2, y, ?_, iruns_seq xs q _ _ o (o + 10) (o + 17) x y1 y R1 R2, ?_, ?_, t2, ?_⟩
  · have s := Nat.add_le_add b1 b2
    have e1 : N1 + 6 * ones (y1 i) + (N2 + 6 * ones (y i)) = N1 + N2 + 6 * ones (y i) + 6 * ones (y1 i) := by lib_nat
    have e2 : 12 * a + 6 * ones (x i) + 1 + (9 * 1 + 6 * ones (y1 i)) = 12 * a + 10 + 6 * ones (x i) + 6 * ones (y1 i) := by
      lib_nat
    rw [e1, e2] at s
    exact Found.Pnp834.le_cancel_r _ _ _ s
  · rw [i2, i1, Nat.add_zero]
    rfl
  · rw [k2 c (Found.Pnp831.beq_symm i c hic) (Found.Pnp831.beq_symm t c htc), c1]
  · intro r ri rc rt
    rw [k2 r ri rt]
    exact k1 r ri rc rt

end Found.Pnp841

#print axioms Found.Pnp841.unA_one
#print axioms Found.Pnp841.unA_zero
#print axioms Found.Pnp841.bitAt_unA_one
#print axioms Found.Pnp841.bitAt_unA_zero
#print axioms Found.Pnp841.field_run
