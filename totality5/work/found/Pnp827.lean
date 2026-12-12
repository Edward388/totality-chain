/-
  T330 piece 827. found/Pnp827 -- the class ACC0 and the ACC0 form of the circuit route (route
  (a)-3: NP_RM not inside ACC0 from the easy-witness cell for ACC0 and a fast check of ACC0
  tables, PNP_MAP 47).

  modLe M f: every MOD gate of f has modulus at most M. InAcc L: for some size polynomial e,
  depth d and modulus bound M, at every input length n some ACC0 formula of size at most pe e n,
  depth at most d and moduli at most M computes L on inputs of length n. ew_acc: if every NP_RM
  language in ACC0 gives the diagonal language ACC0 witnesses for some admissible parameters
  (EW), and the ACC0 tables have a fast check within time A for all admissible parameters (SAT),
  then some NP_RM language is outside ACC0 (as a negated inclusion).
    * modLe, modLeL, InAcc; ew_acc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp824

namespace Found.Pnp827

open Found.Pnp3 (PE pe)
open Found.Pnp191 (asg)
open Found.Pnp815 (AF AFL evA dpA szA)
open Found.Owf4 (InNPrm)
open Found.Pnp667 (FastCheck)
open Found.Pnp824 (ExA EasyAcc frame_acc)

mutual
def modLe (M : Nat) : AF -> Prop
  | .var _ => True
  | .neg f => modLe M f
  | .andG l => modLeL M l
  | .orG l => modLeL M l
  | .modG m l => m <= M /\ modLeL M l
def modLeL (M : Nat) : AFL -> Prop
  | .nil => True
  | .cons f l => modLe M f /\ modLeL M l
end

def InAcc (L : List Bool -> Bool) : Prop :=
  Exists fun e : PE => Exists fun d : Nat => Exists fun M : Nat => forall n : Nat, Exists fun f : AF =>
    szA f <= pe e n /\ dpA f <= d /\ modLe M f /\ forall x : List Bool, x.length = n -> evA (asg x) f = L x

theorem ew_acc (A B : PE) (Ok : (Nat -> Nat) -> (Nat -> Nat) -> Prop)
    (EW : (forall L, InNPrm L -> InAcc L) -> Exists fun m => Exists fun F => Ok m F /\ EasyAcc A B m F)
    (SAT : forall m F, Ok m F -> FastCheck A B (ExA m F)) :
    Not (forall L, InNPrm L -> InAcc L) :=
  fun hall => match EW hall with
    | ⟨m, F, hok, he⟩ => frame_acc A B m F he (SAT m F hok)

end Found.Pnp827

#print axioms Found.Pnp827.ew_acc
