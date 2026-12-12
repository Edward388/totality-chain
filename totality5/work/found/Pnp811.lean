/-
  T330 piece 811. found/Pnp811 -- the machine reads the pc of a log record (route (a)-2, route R1:
  Pnp810 on the log string of Pnp795).

  If string k of the input tuple is the log string encLog w lg T, the position register i holds
  t (w + 2) with t < T, and the pc of the record of step t is below w, the count-ones loop ends at
  its exit within pc (6 B + 6) + 1 steps with pc trues pushed on the counter and i advanced to the
  first bit after the pc field run (cnt_record). Helpers: strAt_log_pc (bits of the pc field read
  through strAt).
    * strAt_log_pc, cnt_record.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp810
import found.Pnp808
import found.Pnp805

namespace Found.Pnp811

open Found.Pnp774 (IIns binV strAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp796 (bitAt_log)
open Found.Pnp799 (IRuns)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp807 (ltB bitAt_ev_pc)
open Found.Pnp808 (ltB_true ltB_self)
open Found.Pnp810 (CntAt trs cnt_run)

theorem strAt_log_pc (xs : List (List Bool)) (k w : Nat) (lg : Nat -> Ev) (T t j : Nat)
    (hk : nthS xs k = some (encLog w lg T)) (ht : t < T) (hj : j < w) :
    strAt xs k (t * (w + 2) + j) = some (ltB j (lg t).pc) := by
  rw [strAt_nthS xs k _ hk, bitAt_log w lg t j T ht (Nat.lt_of_lt_of_le hj (Nat.le_add_right w 2)),
    bitAt_ev_pc w (lg t) j hj]

theorem cnt_record (xs : List (List Bool)) (q : List IIns) (o k i c t z : Nat) (h : CntAt q o k i c t z)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hpc : (lg s).pc < w) (B : Nat) (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (ht : x t = [])
    (hB : (x i).length + (lg s).pc <= B) :
    Exists fun N => Exists fun y => N <= (lg s).pc * (6 * B + 6) + 1 /\ IRuns xs q N o x z y /\
      binV (y i) = s * (w + 2) + (lg s).pc /\ y c = trs (lg s).pc ++ x c /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r := by
  have hb : forall e, e < (lg s).pc -> strAt xs k (s * (w + 2) + 0 + e) = some true := fun e he => by
    rw [Nat.add_zero, strAt_log_pc xs k w lg T s e hk hs (Nat.lt_trans he hpc), ltB_true e _ he]
  have hf : strAt xs k (s * (w + 2) + 0 + (lg s).pc) = some false := by
    rw [Nat.add_zero, strAt_log_pc xs k w lg T s _ hk hs hpc, ltB_self]
  have := cnt_run xs q o k i c t z h hic htc hit (s * (w + 2)) B (lg s).pc 0 x hx ht hb hf hB
  rw [Nat.add_zero] at this
  exact this

end Found.Pnp811

#print axioms Found.Pnp811.strAt_log_pc
#print axioms Found.Pnp811.cnt_record
