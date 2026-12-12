/-
  T330 piece 63. found/Pnp63 -- Cook--Reckhow proof systems and the bridge to P /= NP.

  A proof system for a language L over a machine model of RootComp (Cook--Reckhow 1979) is a
  program that checks proofs w of members x in polynomial time: L x holds iff some w is
  accepted. It is polynomially bounded when every member has an accepted proof of
  polynomial length. Proved:
    * pb_np, np_pb: polynomially bounded proof systems for L are exactly NP certificates for
      L (both directions, by the definitions);
    * cr_bridge: for L in NP, if the complement of L has no polynomially bounded proof
      system, then L is not in P (with Pnp61's laws). For L = SAT, the complement is the
      unsatisfiable CNFs (resolution, Pnp62, is one proof system for it); lower bounds for
      every proof system are the proof complexity route to P /= NP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp61

namespace Found.Pnp63

open Found.RootComp (Machine InP InNP pbound)
open Found.Pnp61 (compl InCoNP Laws p_ne_np_of_np_ne_conp)

/-- A proof system for L checked by program p within the bound c n^k + c. -/
def ProofSystem (M : Machine) (L : List Bool -> Bool) (p : M.Prog) (c k : Nat) : Prop :=
  forall x, L x = true <->
    Exists fun w : List Bool => M.run p (pbound c k (x.length + w.length)) (x ++ w) = some true

/-- Polynomially bounded: every member has an accepted proof of polynomial length. -/
def PolyBounded (M : Machine) (L : List Bool -> Bool) : Prop :=
  Exists fun p : M.Prog => Exists fun c => Exists fun k =>
    forall x, L x = true <->
      Exists fun w : List Bool => w.length <= pbound c k x.length /\
        M.run p (pbound c k (x.length + w.length)) (x ++ w) = some true

theorem pb_np (M : Machine) (L : List Bool -> Bool) (h : PolyBounded M L) : InNP M L := h

theorem np_pb (M : Machine) (L : List Bool -> Bool) (h : InNP M L) : PolyBounded M L := h

theorem cr_bridge (M : Machine) (hl : Laws M) (L : List Bool -> Bool) (hL : InNP M L)
    (hpb : PolyBounded M (compl L) -> False) : InP M L -> False :=
  p_ne_np_of_np_ne_conp M hl L hL (fun hc => hpb (np_pb M (compl L) hc))

end Found.Pnp63

#print axioms Found.Pnp63.pb_np
#print axioms Found.Pnp63.np_pb
#print axioms Found.Pnp63.cr_bridge
