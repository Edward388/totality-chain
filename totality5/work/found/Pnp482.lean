/-
  T330 piece 482. found/Pnp482 -- the bit list extL v cs is the assignment extV v (toF cs) (route
  W, algorithmic side: connecting the counts of Pnp480 with the renamed circuits of Pnp466, whose
  values are stated at extV v c).

  Shifting the place counter shifts the star places (freesK_succ) and the place of a variable
  (posL_succ). On the places of v, the bit list extL v cs read as an assignment is the assignment
  extV v (toF cs) of Pnp393 (toF_extL).
    * freesK_succ, posL_succ, toF_extL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp481
import found.Pnp393
import found.Pnp365
import found.Pnp480

namespace Found.Pnp482

open Found.Pnp365 (get)
open Found.Pnp393 (freesK posL selN optD extV)
open Found.Pnp480 (extL)
open Found.Pnp481 (toF)

theorem freesK_succ : forall (k : Nat) (v : List (Option Bool)), freesK (k + 1) v = (freesK k v).map Nat.succ
  | _, [] => rfl
  | k, none :: v => congrArg (List.cons (k + 1)) (freesK_succ (k + 1) v)
  | k, some _ :: v => freesK_succ (k + 1) v

theorem posL_succ : forall (F : List Nat) (u : Nat), posL (F.map Nat.succ) (u + 1) = posL F u
  | [], _ => rfl
  | x :: F, u => by
    show selN (Nat.beq (x + 1) (u + 1)) 0 (posL (F.map Nat.succ) (u + 1) + 1) = selN (Nat.beq x u) 0 (posL F u + 1)
    rw [posL_succ F u]
    rfl

/-- On the places of v, extL is extV. -/
theorem toF_extL : forall (v : List (Option Bool)) (cs : List Bool) (u : Nat), u < v.length ->
    toF (extL v cs) u = extV v (toF cs) u
  | [], _, _, h => nomatch h
  | some b :: v, cs, 0, _ => rfl
  | some b :: v, cs, u + 1, h => by
    show toF (extL v cs) u = optD (get v u) (toF cs (posL (freesK (0 + 1) v) (u + 1)))
    rw [freesK_succ 0 v, posL_succ]
    exact toF_extL v cs u (Nat.lt_of_succ_lt_succ h)
  | none :: v, [], 0, _ => rfl
  | none :: v, [], u + 1, h => by
    show toF (extL v []) u = optD (get v u) (toF [] (posL (0 :: freesK (0 + 1) v) (u + 1)))
    exact toF_extL v [] u (Nat.lt_of_succ_lt_succ h)
  | none :: v, c :: cs, 0, _ => rfl
  | none :: v, c :: cs, u + 1, h => by
    show toF (extL v cs) u = optD (get v u) (toF (c :: cs) (posL (0 :: freesK (0 + 1) v) (u + 1)))
    have e : posL (0 :: freesK (0 + 1) v) (u + 1) = posL (freesK (0 + 1) v) (u + 1) + 1 := rfl
    rw [e, freesK_succ 0 v, posL_succ]
    exact toF_extL v cs u (Nat.lt_of_succ_lt_succ h)

end Found.Pnp482

#print axioms Found.Pnp482.freesK_succ
#print axioms Found.Pnp482.posL_succ
#print axioms Found.Pnp482.toF_extL
