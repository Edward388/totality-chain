/-
  T330 piece 816. found/Pnp816 -- acceptance as a quantifier over guessed log strings (route (a)-2,
  route R1: the Pi2 / Sigma2 form of a run in which the guess is a bit string).

  PcBound p c0 w: the start pc and every next pc from a pc at most w stay at most w (true for
  w at least the program length and every jump target). Then every log passing LogOK has its pcs
  at most w (pcs_le), and acceptance of the T-step run is: for every string s whose read-off log
  passes the check, the read-off log accepts (run_iff_strings); or: some string's read-off log
  passes and accepts (run_iff_string_ex). The strings can be taken of length (T + 1) (w + 2).
    * PcBound; pcs_le, transfer, run_iff_strings, run_iff_string_ex.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp814
import found.Pnp787

namespace Found.Pnp816

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (Ev nextPc rep LogOK)
open Found.Pnp787 (run_iff_all run_iff_ex)
open Found.Pnp795 (encLog)
open Found.Pnp813 (rdPc_log)
open Found.Pnp814 (lgOf rep_congr logok_string)

def PcBound (p : List IIns) (c0 : Cfg) (w : Nat) : Prop :=
  c0.pc <= w /\ forall pc o, pc <= w -> nextPc pc o (inthI p pc) <= w

theorem pcs_le (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (w : Nat) (hb : PcBound p c0 w)
    (lg : Nat -> Ev) (T : Nat) (h : LogOK xs p c0 lg T) : forall t, t <= T -> (lg t).pc <= w
  | 0, _ => by rw [h.1]; exact hb.1
  | t + 1, ht => by
    rw [(h.2 t ht).1]
    exact hb.2 _ _ (pcs_le xs p c0 w hb lg T h t (Nat.le_of_succ_le ht))

/-- Moving acceptance from the read-off log of the log string back to the log. -/
theorem transfer (p : List IIns) (c0 : Cfg) (w : Nat) (lg : Nat -> Ev) (T : Nat)
    (hw : forall t, t < T + 1 -> (lg t).pc <= w)
    (A : Nat -> (Nat -> List Bool) -> Prop) (hA : forall pc f g, (forall r, f r = g r) -> A pc f -> A pc g) :
    A (lgOf (encLog w lg (T + 1)) w T).pc (fun r => rep p c0.regs (lgOf (encLog w lg (T + 1)) w) r T) <->
      A (lg T).pc (fun r => rep p c0.regs lg r T) := by
  have P : forall u, u < T + 1 -> (lgOf (encLog w lg (T + 1)) w u).pc = (lg u).pc := fun u hu =>
    rdPc_log w lg (T + 1) u hu (hw u hu)
  have R : forall r, rep p c0.regs (lgOf (encLog w lg (T + 1)) w) r T = rep p c0.regs lg r T := fun r =>
    rep_congr p c0.regs _ lg r T (fun u hu => P u (Nat.lt_trans hu (Nat.lt_succ_self T)))
  have e : (lgOf (encLog w lg (T + 1)) w T).pc = (lg T).pc := P T (Nat.lt_succ_self T)
  rw [e]
  exact Iff.intro (hA _ _ _ R) (hA _ _ _ (fun r => (R r).symm))

theorem run_iff_strings (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (w T : Nat) (hb : PcBound p c0 w)
    (A : Nat -> (Nat -> List Bool) -> Prop) (hA : forall pc f g, (forall r, f r = g r) -> A pc f -> A pc g) :
    A (irun xs p T c0).pc (irun xs p T c0).regs <->
      forall s, LogOK xs p c0 (lgOf s w) T -> A (lgOf s w T).pc (fun r => rep p c0.regs (lgOf s w) r T) := by
  refine (run_iff_all xs p c0 T A hA).trans (Iff.intro (fun h s hs => h _ hs) (fun h lg hok => ?_))
  have hw : forall t, t < T + 1 -> (lg t).pc <= w := fun t ht =>
    pcs_le xs p c0 w hb lg T hok t (Nat.le_of_lt_succ ht)
  have hs := (logok_string xs p c0 w lg T (T + 1) (Nat.lt_succ_self T) hw).2 hok
  exact (transfer p c0 w lg T hw A hA).1 (h _ hs)

theorem run_iff_string_ex (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (w T : Nat) (hb : PcBound p c0 w)
    (A : Nat -> (Nat -> List Bool) -> Prop) (hA : forall pc f g, (forall r, f r = g r) -> A pc f -> A pc g) :
    A (irun xs p T c0).pc (irun xs p T c0).regs <->
      Exists fun s => LogOK xs p c0 (lgOf s w) T /\ A (lgOf s w T).pc (fun r => rep p c0.regs (lgOf s w) r T) := by
  refine (run_iff_ex xs p c0 T A hA).trans (Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨lg, hok, ha⟩ := h
    have hw : forall t, t < T + 1 -> (lg t).pc <= w := fun t ht =>
      pcs_le xs p c0 w hb lg T hok t (Nat.le_of_lt_succ ht)
    exact ⟨encLog w lg (T + 1), (logok_string xs p c0 w lg T (T + 1) (Nat.lt_succ_self T) hw).2 hok,
      (transfer p c0 w lg T hw A hA).2 ha⟩
  · obtain ⟨s, hs, ha⟩ := h
    exact ⟨lgOf s w, hs, ha⟩

end Found.Pnp816

#print axioms Found.Pnp816.pcs_le
#print axioms Found.Pnp816.transfer
#print axioms Found.Pnp816.run_iff_strings
#print axioms Found.Pnp816.run_iff_string_ex
