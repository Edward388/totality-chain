/-
  T330 piece 2339. found/Pnp2339 -- the register check read off the bit string of the record (cell 3, step (S0'):
  the replay verifier reads the witness two bits at a time).

  stkC p r k pc s l runs the check stk of Pnp2300 for register r directly on a bit string l, reading one entry
  (false = none, true b = some b) per round with fuel k. stkC_rcode: on the code of a record t with |t| <= k it is
  exactly stk p r pc s t. replayC is the counter path read the same way, replayC_rcode the same statement for
  replay. So the verifier never decodes the record as a whole: each register pass is one left-to-right sweep of the
  witness string.
    * mcase, mcong, stkC, stk_cons, stkC_ent, stkC_nil, stkC_rcode, replayC, replayC_ent, replayC_nil, replay_nil, replay_cons, replayC_rcode.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2338
import found.Pnp2300

namespace Found.Pnp2339

set_option autoImplicit false

open Found.Pnp20 (Ins nthI)
open Found.Pnp2300 (nextPc stkStep stk replay)
open Found.Pnp2338 (ent rcode)

def mcase (v : Option (List Bool)) (f : List Bool -> Bool) : Bool :=
  match v with
  | none => false
  | some s => f s

theorem mcong (v : Option (List Bool)) (f g : List Bool -> Bool) (h : forall s, f s = g s) :
    mcase v f = mcase v g := by
  cases v with
  | none => rfl
  | some s => exact h s

def stkC (p : List Ins) (r : Nat) : Nat -> Nat -> List Bool -> List Bool -> Bool
  | 0, _, _, _ => true
  | _ + 1, _, _, [] => true
  | k + 1, pc, s, false :: l => mcase (stkStep r (nthI p pc) s none) (fun s' => stkC p r k (nextPc (nthI p pc) pc none) s' l)
  | _ + 1, _, _, [true] => true
  | k + 1, pc, s, true :: b :: l =>
    mcase (stkStep r (nthI p pc) s (some b)) (fun s' => stkC p r k (nextPc (nthI p pc) pc (some b)) s' l)

theorem stk_cons (p : List Ins) (r pc : Nat) (s : List Bool) (o : Option Bool) (t : List (Option Bool)) :
    stk p r pc s (o :: t) = mcase (stkStep r (nthI p pc) s o) (fun s' => stk p r (nextPc (nthI p pc) pc o) s' t) := by
  show (match stkStep r (nthI p pc) s o with
    | none => false
    | some s' => stk p r (nextPc (nthI p pc) pc o) s' t) = _
  cases stkStep r (nthI p pc) s o with
  | none => rfl
  | some s' => rfl

theorem stkC_ent (p : List Ins) (r k pc : Nat) (s : List Bool) (o : Option Bool) (l : List Bool) :
    stkC p r (k + 1) pc s (ent o ++ l) = mcase (stkStep r (nthI p pc) s o) (fun s' => stkC p r k (nextPc (nthI p pc) pc o) s' l) := by
  cases o with
  | none => rfl
  | some b => rfl

theorem stkC_nil (p : List Ins) (r : Nat) : forall (k pc : Nat) (s : List Bool), stkC p r k pc s [] = true
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem stkC_rcode (p : List Ins) (r : Nat) :
    forall (t : List (Option Bool)) (k pc : Nat) (s : List Bool), t.length <= k -> stkC p r k pc s (rcode t) = stk p r pc s t
  | [], k, pc, s, _ => stkC_nil p r k pc s
  | _ :: _, 0, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | o :: t, k + 1, pc, s, h => by
    show stkC p r (k + 1) pc s (ent o ++ rcode t) = stk p r pc s (o :: t)
    rw [stkC_ent, stk_cons]
    exact mcong _ _ _ (fun s' => stkC_rcode p r t k _ s' (Nat.le_of_succ_le_succ h))

def replayC (p : List Ins) : Nat -> Nat -> List Bool -> Nat
  | 0, pc, _ => pc
  | _ + 1, pc, [] => pc
  | k + 1, pc, false :: l => replayC p k (nextPc (nthI p pc) pc none) l
  | _ + 1, pc, [true] => pc
  | k + 1, pc, true :: b :: l => replayC p k (nextPc (nthI p pc) pc (some b)) l

theorem replayC_ent (p : List Ins) (k pc : Nat) (o : Option Bool) (l : List Bool) :
    replayC p (k + 1) pc (ent o ++ l) = replayC p k (nextPc (nthI p pc) pc o) l := by
  cases o with
  | none => rfl
  | some b => rfl

theorem replayC_nil (p : List Ins) : forall (k pc : Nat), replayC p k pc [] = pc
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem replay_nil (p : List Ins) (pc : Nat) : replay p pc [] = pc := rfl

theorem replay_cons (p : List Ins) (pc : Nat) (o : Option Bool) (t : List (Option Bool)) :
    replay p pc (o :: t) = replay p (nextPc (nthI p pc) pc o) t := rfl

theorem replayC_rcode (p : List Ins) :
    forall (t : List (Option Bool)) (k pc : Nat), t.length <= k -> replayC p k pc (rcode t) = replay p pc t
  | [], k, pc, _ => replayC_nil p k pc
  | _ :: _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | o :: t, k + 1, pc, h => by
    show replayC p (k + 1) pc (ent o ++ rcode t) = replay p pc (o :: t)
    rw [replayC_ent, replay_cons]
    exact replayC_rcode p t k _ (Nat.le_of_succ_le_succ h)

end Found.Pnp2339
#print axioms Found.Pnp2339.mcase
#print axioms Found.Pnp2339.mcong
#print axioms Found.Pnp2339.stkC
#print axioms Found.Pnp2339.stk_cons
#print axioms Found.Pnp2339.stkC_ent
#print axioms Found.Pnp2339.stkC_nil
#print axioms Found.Pnp2339.stkC_rcode
#print axioms Found.Pnp2339.replayC
#print axioms Found.Pnp2339.replayC_ent
#print axioms Found.Pnp2339.replayC_nil
#print axioms Found.Pnp2339.replay_nil
#print axioms Found.Pnp2339.replay_cons
#print axioms Found.Pnp2339.replayC_rcode
