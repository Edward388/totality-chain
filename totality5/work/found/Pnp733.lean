/-
  T330 piece 733. found/Pnp733 -- a fixed-width state for the track machine (route (a)-3, step
  (a3-2): the circuit simulation needs every next state to have width m).

  The next-state map of mach p R W (Pnp56) keeps the width W + 2 on states of that width, but not on
  the short lists [] and [x] (nxt_len). machF M cuts or pads every next state to width M.m (fitL);
  on a start state of width M.m it runs exactly like M (runF) as long as M keeps the width
  (Pres M), and its next states always have width M.m (machF_next), as Pnp715.tmk_circuit asks.
    * fitL, machF, Pres; fitL_len, fitL_id, machF_next, runF, selR_len2, nxt_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp56

namespace Found.Pnp733

open Found.Pnp20 (Ins selR nthI)
open Found.Pnp43 (TMk symAt)
open Found.Pnp44 (TCk tmRun tmStep)
open Found.Pnp56 (mach nxt iNext qNext code code_len cnt)

/-- Cut or pad to width n. -/
def fitL : Nat -> List Bool -> List Bool
  | 0, _ => []
  | n + 1, [] => false :: fitL n []
  | n + 1, x :: l => x :: fitL n l

theorem fitL_len : forall n l, (fitL n l).length = n
  | 0, _ => rfl
  | n + 1, [] => congrArg Nat.succ (fitL_len n [])
  | n + 1, _ :: l => congrArg Nat.succ (fitL_len n l)

theorem fitL_id : forall n (l : List Bool), l.length = n -> fitL n l = l
  | 0, [], _ => rfl
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | n + 1, x :: l, h => congrArg (List.cons x) (fitL_id n l (Nat.succ.inj h))

/-- M with every next state cut or padded to width M.m. -/
def machF (M : TMk) : TMk := TMk.mk M.m M.k (fun a s => fitL M.m (M.next a s)) M.write M.right

theorem machF_next (M : TMk) (a s : List Bool) : ((machF M).next a s).length = (machF M).m :=
  fitL_len M.m (M.next a s)

/-- M keeps the width of states. -/
def Pres (M : TMk) : Prop := forall a s, a.length = M.m -> (M.next a s).length = M.m

theorem runF (M : TMk) (hP : Pres M) (c : TCk) (hq : c.q.length = M.m) :
    forall t, tmRun (machF M) t c = tmRun M t c /\ (tmRun M t c).q.length = M.m
  | 0 => And.intro rfl hq
  | t + 1 => by
    have ih := runF M hP c hq t
    have e1 : ((tmRun M t c).q.length = M.m) := ih.2
    have e2 : (M.next (tmRun M t c).q (symAt M (tmRun M t c).tape (tmRun M t c).pos)).length = M.m :=
      hP _ _ e1
    refine And.intro ?_ e2
    show tmStep (machF M) (tmRun (machF M) t c) = tmStep M (tmRun M t c)
    rw [ih.1]
    show TCk.mk _ _ (fitL M.m (M.next (tmRun M t c).q (symAt M (tmRun M t c).tape (tmRun M t c).pos))) = _
    rw [fitL_id M.m _ e2]
    rfl

theorem selR_len2 (n : Nat) : forall (b : Bool) (u v : List Bool), u.length = n -> v.length = n -> (selR b u v).length = n
  | true, _, _, hu, _ => hu
  | false, _, _, _, hv => hv

/-- The next-state map of the track machine keeps the width W + 2. -/
theorem nxt_len (p : List Ins) (R W : Nat) : Pres (mach p R W) := by
  intro a s ha
  show (nxt p R W a s).length = W + 2
  match a, ha with
  | false :: false :: c, ha =>
    have hc : c.length + 2 = W + 2 := ha
    exact selR_len2 (W + 2) _ _ _ hc hc
  | true :: false :: c, ha =>
    have hc : c.length + 2 = W + 2 := ha
    show (iNext W c s (nthI p (cnt c))).length = W + 2
    cases nthI p (cnt c) with
    | none => exact hc
    | some i =>
      cases i with
      | push rr b => exact selR_len2 (W + 2) _ _ _ hc (code_len W _)
      | pop rr e z o => exact selR_len2 (W + 2) _ _ _ hc (selR_len2 (W + 2) _ _ _ (code_len W e) hc)
      | jmp l => exact code_len W l
  | false :: true :: c, ha =>
    have hc : c.length + 2 = W + 2 := ha
    show (qNext R W c s (nthI p (cnt c))).length = W + 2
    cases nthI p (cnt c) with
    | none => exact hc
    | some i =>
      cases i with
      | push rr b => exact hc
      | pop rr e z o => exact code_len W _
      | jmp l => exact hc
  | true :: true :: c, ha => exact ha
  | [], ha => exact absurd ha (fun h => Nat.noConfusion h)
  | [_], ha => exact absurd ha (fun h => Nat.noConfusion (Nat.succ.inj h))

end Found.Pnp733

#print axioms Found.Pnp733.fitL_len
#print axioms Found.Pnp733.fitL_id
#print axioms Found.Pnp733.machF_next
#print axioms Found.Pnp733.runF
#print axioms Found.Pnp733.selR_len2
#print axioms Found.Pnp733.nxt_len
