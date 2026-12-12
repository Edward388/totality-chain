/-
  T330 piece 825. found/Pnp825 -- records carrying the register effect (route (a)-2, route R1: a
  register pass reads only the records, and the effect is checked against the program in the
  local branch of its step, so no pass fetches instructions).

  Eff is the effect of an instruction: a push of bit b on r, a pop of r, an indexed read of
  string k at the position in register i, or nothing. effOf reads it off an instruction; effStep r applies it to register r. Along a sequence
  of guessed effects ef, repE replays register r. If every guessed effect up to t is the effect of
  the instruction at the logged pc, the replay equals Pnp786.rep (repE_rep); applying an effect is
  repStep (effStep_effOf); the register deciding the outcome and the predicted outcome agree with
  Pnp790.regOf and Pnp790.outR (regE_effOf, outE_effOf).
    * Eff, effOf, effStep, repE, regE, outE; effStep_effOf, repE_rep, regE_effOf, outE_effOf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp790

namespace Found.Pnp825

open Found.Pnp20 (Ins selR)
open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev tl repStep rep)

inductive Eff where
  | none : Eff
  | push : Nat -> Bool -> Eff
  | pop : Nat -> Eff
  | rd : Nat -> Nat -> Eff   -- string, index register (no change to registers)

def effOf : Option IIns -> Eff
  | some (.base (.push r b)) => .push r b
  | some (.base (.pop r _ _ _)) => .pop r
  | some (.base (.jmp _)) => .none
  | some (.rdx k i _ _ _) => .rd k i
  | none => .none

def effStep (r : Nat) (s : List Bool) : Eff -> List Bool
  | .none => s
  | .push r' b => selR (Nat.beq r r') (b :: s) s
  | .pop r' => selR (Nat.beq r r') (tl s) s
  | .rd _ _ => s

theorem effStep_effOf (r : Nat) (s : List Bool) : forall ins : Option IIns, effStep r s (effOf ins) = repStep r s ins
  | some (.base (.push _ _)) => rfl
  | some (.base (.pop _ _ _ _)) => rfl
  | some (.base (.jmp _)) => rfl
  | some (.rdx _ _ _ _ _) => rfl
  | none => rfl

def repE (x0 : Nat -> List Bool) (ef : Nat -> Eff) (r : Nat) : Nat -> List Bool
  | 0 => x0 r
  | t + 1 => effStep r (repE x0 ef r t) (ef t)

theorem repE_rep (p : List IIns) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (ef : Nat -> Eff) (r : Nat) :
    forall t, (forall u, u < t -> ef u = effOf (inthI p (lg u).pc)) -> repE x0 ef r t = rep p x0 lg r t
  | 0, _ => rfl
  | t + 1, h => by
    show effStep r (repE x0 ef r t) (ef t) = repStep r (rep p x0 lg r t) (inthI p (lg t).pc)
    rw [repE_rep p x0 lg ef r t (fun u hu => h u (Nat.lt_trans hu (Nat.lt_succ_self t))),
      h t (Nat.lt_succ_self t), effStep_effOf]

/-- The register whose contents decide the outcome. -/
def regE : Eff -> Option Nat
  | .pop r => some r
  | .rd _ i => some i
  | .none => none
  | .push _ _ => none

/-- The outcome predicted from the contents s of that register. -/
def outE (xs : List (List Bool)) (s : List Bool) : Eff -> Option Bool
  | .pop _ => Found.Pnp786.hd? s
  | .rd k _ => Found.Pnp774.strAt xs k (Found.Pnp774.binV s)
  | .none => none
  | .push _ _ => none

theorem regE_effOf : forall ins : Option IIns, regE (effOf ins) = Found.Pnp790.regOf ins
  | some (.base (.push _ _)) => rfl
  | some (.base (.pop _ _ _ _)) => rfl
  | some (.base (.jmp _)) => rfl
  | some (.rdx _ _ _ _ _) => rfl
  | none => rfl

theorem outE_effOf (xs : List (List Bool)) (s : List Bool) : forall ins : Option IIns,
    outE xs s (effOf ins) = Found.Pnp790.outR xs s ins
  | some (.base (.push _ _)) => rfl
  | some (.base (.pop _ _ _ _)) => rfl
  | some (.base (.jmp _)) => rfl
  | some (.rdx _ _ _ _ _) => rfl
  | none => rfl

end Found.Pnp825

#print axioms Found.Pnp825.effStep_effOf
#print axioms Found.Pnp825.repE_rep
#print axioms Found.Pnp825.regE_effOf
#print axioms Found.Pnp825.outE_effOf
