/-
  T330 piece 795. found/Pnp795 -- a run log as a bit string of fixed-width records (route (a)-2,
  route R1: the last-phase guess the universal simulator reads in order).

  A pc at most w is written in w bits as a run of ones then zeros (uW; its leading ones count
  the pc back: lead_uW, using Pnp779.lead; pcs of one program are bounded, so w is a constant of
  the simulated program). An outcome takes two bits (encO2, decO2_encO2). An event is the w + 2
  bits of its pc and outcome (encEv), a log of T events is their concatenation (encLog), of length
  T (w + 2) (len_encLog). Reading the record of step t means reading positions t (w + 2) to
  t (w + 2) + w + 1, so the simulator walks the log with one binary counter.
    * uW, encO2, decO2, encEv, encLog; len_uW, lead_uW, decO2_encO2, len_encEv, len_encLog.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp786
import found.Pnp775
import found.Pnp98
import found.Pnp779

namespace Found.Pnp795

open Found.Pnp9 (pow2)
open Found.Pnp774 (binV)
open Found.Pnp786 (Ev)
open Found.Pnp763 (len_app')

/-- n <= w in w bits: n ones, then zeros. -/
def uW : Nat -> Nat -> List Bool
  | 0, _ => []
  | w + 1, 0 => false :: uW w 0
  | w + 1, n + 1 => true :: uW w n

theorem len_uW : forall (w n : Nat), (uW w n).length = w
  | 0, _ => rfl
  | w + 1, 0 => congrArg Nat.succ (len_uW w 0)
  | w + 1, n + 1 => congrArg Nat.succ (len_uW w n)

theorem lead_uW : forall (w n : Nat), n <= w -> Found.Pnp779.lead (uW w n) = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | w + 1, n + 1, h => congrArg Nat.succ (lead_uW w n (Nat.le_of_succ_le_succ h))

def encO2 : Option Bool -> List Bool
  | none => [false, false]
  | some b => [true, b]

def decO2 : Bool -> Bool -> Option Bool
  | false, _ => none
  | true, b => some b

theorem decO2_encO2 : forall o : Option Bool,
    Exists fun a : Bool => Exists fun b : Bool => encO2 o = [a, b] /\ decO2 a b = o
  | none => ⟨false, false, rfl, rfl⟩
  | some b => ⟨true, b, rfl, rfl⟩

def encEv (w : Nat) (e : Ev) : List Bool := uW w e.pc ++ encO2 e.out

theorem len_encEv (w : Nat) (e : Ev) : (encEv w e).length = w + 2 := by
  show (uW w e.pc ++ encO2 e.out).length = w + 2
  rw [len_app', len_uW]
  cases e.out with
  | none => rfl
  | some _ => rfl

def encLog (w : Nat) (lg : Nat -> Ev) : Nat -> List Bool
  | 0 => []
  | T + 1 => encLog w lg T ++ encEv w (lg T)

theorem len_encLog (w : Nat) (lg : Nat -> Ev) : forall T, (encLog w lg T).length = T * (w + 2)
  | 0 => (Nat.zero_mul _).symm
  | T + 1 => by
    show (encLog w lg T ++ encEv w (lg T)).length = (T + 1) * (w + 2)
    rw [len_app', len_encLog w lg T, len_encEv, Nat.succ_mul]

end Found.Pnp795

#print axioms Found.Pnp795.len_uW
#print axioms Found.Pnp795.lead_uW
#print axioms Found.Pnp795.decO2_encO2
#print axioms Found.Pnp795.len_encEv
#print axioms Found.Pnp795.len_encLog
