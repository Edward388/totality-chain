/-
  T330 piece 717. found/Pnp717 -- after its program halts, the track machine never changes its tape
  (route (a)-3, step (a3-2): a circuit of one fixed depth for every input of a length).

  A circuit must run the same number T of steps on every input of length n, while the track machine
  of a register program (Pnp56) reaches its halting state code W o at some time K <= T. Once the
  state is code W o or ist W o for a counter o past the program (nthI p o = none), every write is the
  identity and the next state is again code W o or ist W o (wrt_code, wrt_ist, nxt_code, nxt_ist).
  So the tape at every later time is the tape at K (frozen): the registers stay laid where the run
  left them, and the circuit can read the output at time T.
    * HaltQ; selR_same, wrt_code, wrt_ist, nxt_code, nxt_ist, step_frozen, frozen.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp712

namespace Found.Pnp717

open Found.Pnp20 (Ins selR nthI)
open Found.Pnp43 (TMk symAt)
open Found.Pnp44 (TCk tmStep tmRun)
open Found.Pnp45 (TEq tapeN_keep)
open Found.Pnp56 (code ist thm cnt mach wrt nxt)

/-- The two states of a halted program. -/
def HaltQ (W o : Nat) (q : List Bool) : Prop := q = code W o \/ q = ist W o

theorem selR_same : forall (b : Bool) (s : List Bool), selR b s s = s
  | true, _ => rfl
  | false, _ => rfl

theorem wrt_code (p : List Ins) (R W o : Nat) (s : List Bool) : wrt p R (code W o) s = s :=
  selR_same _ s

theorem wrt_ist (p : List Ins) (R W o : Nat) (hn : nthI p (cnt (thm W o)) = none) (s : List Bool) :
    wrt p R (ist W o) s = s := by
  show selR (Found.Pnp7.nthd s 0) s (Found.Pnp56.iWr R s (nthI p (cnt (thm W o)))) = s
  rw [hn]
  exact selR_same _ s

theorem nxt_code (p : List Ins) (R W o : Nat) (s : List Bool) : HaltQ W o (nxt p R W (code W o) s) := by
  show HaltQ W o (selR (Found.Pnp55.anyT s Found.Pnp56.trA R) (code W o) (ist W o))
  cases Found.Pnp55.anyT s Found.Pnp56.trA R with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

theorem nxt_ist (p : List Ins) (R W o : Nat) (hn : nthI p (cnt (thm W o)) = none) (s : List Bool) :
    HaltQ W o (nxt p R W (ist W o) s) := by
  show HaltQ W o (Found.Pnp56.iNext W (thm W o) s (nthI p (cnt (thm W o))))
  rw [hn]
  exact Or.inr rfl

theorem step_frozen (p : List Ins) (R W o : Nat) (hn : nthI p (cnt (thm W o)) = none) (c : TCk)
    (hq : HaltQ W o c.q) : HaltQ W o (tmStep (mach p R W) c).q /\ TEq (mach p R W) (tmStep (mach p R W) c).tape c.tape := by
  cases hq with
  | inl e =>
    refine ⟨?_, ?_⟩
    · show HaltQ W o (nxt p R W c.q (symAt (mach p R W) c.tape c.pos))
      rw [e]; exact nxt_code p R W o _
    · exact tapeN_keep (mach p R W) c.tape c.pos c.q (by
        show wrt p R c.q (symAt (mach p R W) c.tape c.pos) = _
        rw [e]; exact wrt_code p R W o _)
  | inr e =>
    refine ⟨?_, ?_⟩
    · show HaltQ W o (nxt p R W c.q (symAt (mach p R W) c.tape c.pos))
      rw [e]; exact nxt_ist p R W o hn _
    · exact tapeN_keep (mach p R W) c.tape c.pos c.q (by
        show wrt p R c.q (symAt (mach p R W) c.tape c.pos) = _
        rw [e]; exact wrt_ist p R W o hn _)

/-- From a halted state on, the tape does not change. -/
theorem frozen (p : List Ins) (R W o : Nat) (hn : nthI p (cnt (thm W o)) = none) (c : TCk)
    (hq : HaltQ W o c.q) : forall t, HaltQ W o (tmRun (mach p R W) t c).q /\
      TEq (mach p R W) (tmRun (mach p R W) t c).tape c.tape
  | 0 => ⟨hq, fun _ _ _ => rfl⟩
  | t + 1 => by
    have ih := frozen p R W o hn c hq t
    have s := step_frozen p R W o hn _ ih.1
    exact ⟨s.1, fun j i hi => (s.2 j i hi).trans (ih.2 j i hi)⟩

end Found.Pnp717

#print axioms Found.Pnp717.selR_same
#print axioms Found.Pnp717.wrt_code
#print axioms Found.Pnp717.wrt_ist
#print axioms Found.Pnp717.nxt_code
#print axioms Found.Pnp717.nxt_ist
#print axioms Found.Pnp717.step_frozen
#print axioms Found.Pnp717.frozen
