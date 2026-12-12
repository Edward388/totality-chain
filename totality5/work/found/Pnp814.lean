/-
  T330 piece 814. found/Pnp814 -- the whole log check read off the log string (route (a)-2,
  route R1: every condition of LogOK is a condition on the bits of the guessed string).

  lgOf s w is the log read off a string (pc by counting ones, outcome from two bits). The replay
  of a register depends only on the pcs before the step (rep_congr), and LogOK depends only on the
  events up to T (logok_congr). On the log string encLog w lg T' of a log whose pcs are at most w,
  with T < T', the log read off the string passes the check exactly when lg does (logok_string).
    * lgOf; rep_congr, logok_congr, logok_string.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp813

namespace Found.Pnp814

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev rep LogOK)
open Found.Pnp795 (encLog)
open Found.Pnp813 (rdPc rdOut rdPc_log rdOut_log)

def lgOf (s : List Bool) (w : Nat) (t : Nat) : Ev := ⟨rdPc s w t, rdOut s w t⟩

theorem rep_congr (p : List IIns) (x0 : Nat -> List Bool) (lg lg' : Nat -> Ev) (r : Nat) :
    forall t, (forall u, u < t -> (lg u).pc = (lg' u).pc) -> rep p x0 lg r t = rep p x0 lg' r t
  | 0, _ => rfl
  | t + 1, h => by
    show Found.Pnp786.repStep r (rep p x0 lg r t) (inthI p (lg t).pc) =
      Found.Pnp786.repStep r (rep p x0 lg' r t) (inthI p (lg' t).pc)
    rw [rep_congr p x0 lg lg' r t (fun u hu => h u (Nat.lt_trans hu (Nat.lt_succ_self t))),
      h t (Nat.lt_succ_self t)]

theorem logok_congr (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg lg' : Nat -> Ev) (T : Nat)
    (hp : forall u, u <= T -> (lg u).pc = (lg' u).pc) (ho : forall u, u < T -> (lg u).out = (lg' u).out) :
    LogOK xs p c0 lg T -> LogOK xs p c0 lg' T := fun h => by
  refine ⟨(hp 0 (Nat.zero_le T)).symm.trans h.1, fun t ht => ?_⟩
  have e := h.2 t ht
  have hpt := hp t (Nat.le_of_lt ht)
  have hr : forall r, rep p c0.regs lg r t = rep p c0.regs lg' r t := fun r =>
    rep_congr p c0.regs lg lg' r t (fun u hu => hp u (Nat.le_of_lt (Nat.lt_trans hu ht)))
  refine ⟨?_, ?_⟩
  · rw [← hp (t + 1) (Nat.succ_le_of_lt ht), ← hpt, ← ho t ht]
    exact e.1
  · rw [← ho t ht, ← hpt, e.2]
    exact Found.Pnp786.outOf_congr xs _ _ hr _

theorem logok_string (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (w : Nat) (lg : Nat -> Ev) (T T' : Nat)
    (hT : T < T') (hw : forall t, t < T' -> (lg t).pc <= w) :
    LogOK xs p c0 (lgOf (encLog w lg T') w) T <-> LogOK xs p c0 lg T := by
  have P : forall u, u <= T -> (lgOf (encLog w lg T') w u).pc = (lg u).pc := fun u hu =>
    rdPc_log w lg T' u (Nat.lt_of_le_of_lt hu hT) (hw u (Nat.lt_of_le_of_lt hu hT))
  have O : forall u, u < T -> (lgOf (encLog w lg T') w u).out = (lg u).out := fun u hu =>
    rdOut_log w lg T' u (Nat.lt_trans hu hT)
  exact Iff.intro (logok_congr xs p c0 _ _ T P O)
    (logok_congr xs p c0 _ _ T (fun u hu => (P u hu).symm) (fun u hu => (O u hu).symm))

end Found.Pnp814

#print axioms Found.Pnp814.rep_congr
#print axioms Found.Pnp814.logok_congr
#print axioms Found.Pnp814.logok_string
