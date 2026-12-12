/-
  T330 piece 813. found/Pnp813 -- the pc check read off the log string (route (a)-2, route R1:
  the specification of the pc pass on the bits the simulator reads).

  rdPc s w t counts ones at the record of step t (Pnp808.cntT); rdOut s w t decodes the two
  outcome bits. On the log string encLog w lg T' with t < T' and every pc of the log below w, they
  return the pc and the outcome of step t (rdPc_log, rdOut_log). PcOKs states the pc check with
  these reads only; on a log string of at least T + 1 records it is the pc check PcOK of Pnp790
  (pcoks_iff).
    * rdPc, decOut, rdOut, PcOKs; rdOut_enc, rdPc_log, rdOut_log, pcoks_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp808
import found.Pnp790

namespace Found.Pnp813

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI bitAt)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp790 (regOf PcOK)
open Found.Pnp795 (encO2 encEv encLog)
open Found.Pnp796 (bitAt_log)
open Found.Pnp807 (bitAt_out0 bitAt_out1)
open Found.Pnp808 (cntT cnt_pc)

def rdPc (s : List Bool) (w t : Nat) : Nat := cntT s (t * (w + 2)) w

def decOut : Option Bool -> Option Bool -> Option Bool
  | some true, some b => some b
  | some true, none => none
  | some false, _ => none
  | none, _ => none

def rdOut (s : List Bool) (w t : Nat) : Option Bool :=
  decOut (bitAt s (t * (w + 2) + w)) (bitAt s (t * (w + 2) + (w + 1)))

theorem rdOut_enc : forall o : Option Bool, decOut (bitAt (encO2 o) 0) (bitAt (encO2 o) 1) = o
  | none => rfl
  | some false => rfl
  | some true => rfl

theorem rdPc_log (w : Nat) (lg : Nat -> Ev) (T t : Nat) (ht : t < T) (hpc : (lg t).pc <= w) :
    rdPc (encLog w lg T) w t = (lg t).pc :=
  cnt_pc w lg T t ht hpc

theorem rdOut_log (w : Nat) (lg : Nat -> Ev) (T t : Nat) (ht : t < T) : rdOut (encLog w lg T) w t = (lg t).out := by
  show decOut (bitAt (encLog w lg T) (t * (w + 2) + w)) (bitAt (encLog w lg T) (t * (w + 2) + (w + 1))) = _
  rw [bitAt_log w lg t w T ht (Nat.lt_succ_of_le (Nat.le_succ w)),
    bitAt_log w lg t (w + 1) T ht (Nat.lt_succ_self (w + 1)), bitAt_out0, bitAt_out1]
  exact rdOut_enc (lg t).out

/-- The pc check on the bits of a log string. -/
def PcOKs (p : List IIns) (c0 : Cfg) (s : List Bool) (w T : Nat) : Prop :=
  rdPc s w 0 = c0.pc /\
    (forall t, t < T -> rdPc s w (t + 1) = nextPc (rdPc s w t) (rdOut s w t) (inthI p (rdPc s w t))) /\
    (forall t, t < T -> regOf (inthI p (rdPc s w t)) = none -> rdOut s w t = none)

theorem pcoks_iff (p : List IIns) (c0 : Cfg) (w : Nat) (lg : Nat -> Ev) (T T' : Nat) (hT : T < T')
    (hw : forall t, t < T' -> (lg t).pc <= w) :
    PcOKs p c0 (encLog w lg T') w T <-> PcOK p c0 lg T := by
  have P : forall t, t < T' -> rdPc (encLog w lg T') w t = (lg t).pc := fun t ht => rdPc_log w lg T' t ht (hw t ht)
  have O : forall t, t < T' -> rdOut (encLog w lg T') w t = (lg t).out := fun t ht => rdOut_log w lg T' t ht
  have lt1 : forall t, t < T -> t < T' := fun t ht => Nat.lt_trans ht hT
  have lt2 : forall t, t < T -> t + 1 < T' := fun t ht => Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ht) hT
  have h0 : 0 < T' := Nat.lt_of_le_of_lt (Nat.zero_le T) hT
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · refine ⟨?_, fun t ht => ?_, fun t ht hr => ?_⟩
    · rw [← P 0 h0]; exact h.1
    · have e := h.2.1 t ht
      rw [P (t + 1) (lt2 t ht), P t (lt1 t ht), O t (lt1 t ht)] at e
      exact e
    · have e := h.2.2 t ht
      rw [P t (lt1 t ht), O t (lt1 t ht)] at e
      exact e hr
  · refine ⟨?_, fun t ht => ?_, fun t ht hr => ?_⟩
    · rw [P 0 h0]; exact h.1
    · rw [P (t + 1) (lt2 t ht), P t (lt1 t ht), O t (lt1 t ht)]
      exact h.2.1 t ht
    · rw [P t (lt1 t ht)] at hr
      rw [O t (lt1 t ht)]
      exact h.2.2 t ht hr

end Found.Pnp813

#print axioms Found.Pnp813.rdOut_enc
#print axioms Found.Pnp813.rdPc_log
#print axioms Found.Pnp813.rdOut_log
#print axioms Found.Pnp813.pcoks_iff
