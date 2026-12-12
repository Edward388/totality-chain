/-
  T330 piece 353. found/Pnp353 -- block variables are coded by positions in the term (route W,
  algorithmic side: sixteenth piece toward satisfiability of bounded-depth circuits; Razborov's
  code names the block's variables by their positions in the term, at most w choices each, so the
  code needs no names of variables).

  nthV t i is the variable of the i-th literal of t. pick t S reads the variables at the positions S.
  Every list B of variables of t is pick t S for a list S of positions below |t| with |S| = |B|
  (code_pos).
    * nthV, pick;
    * nthV_mem, code_pos.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp352

namespace Found.Pnp353

open Found.Pnp337 (Term)
open Found.Pnp339 (vs)
open Found.Pnp115 (mem_cons_cases)

/-- The variable of the i-th literal. -/
def nthV : Term -> Nat -> Option Nat
  | [], _ => none
  | l :: _, 0 => some l.2
  | _ :: t, i + 1 => nthV t i

/-- The variables at the positions S. -/
def pick (t : Term) : List Nat -> List Nat
  | [] => []
  | i :: S => match nthV t i with
    | some v => v :: pick t S
    | none => pick t S

theorem nthV_mem : forall (t : Term) (v : Nat), v ∈ vs t ->
    Exists fun i : Nat => i < t.length /\ nthV t i = some v
  | [], _, h => nomatch h
  | l :: t, v, h => by
    cases mem_cons_cases h with
    | inl e => exact ⟨0, Nat.succ_pos _, by rw [e]; rfl⟩
    | inr h' =>
      obtain ⟨i, hi, e⟩ := nthV_mem t v h'
      exact ⟨i + 1, Nat.succ_lt_succ hi, e⟩

/-- Every list of variables of t is read from a list of positions of the same length. -/
theorem code_pos (t : Term) : forall B : List Nat, (forall v, v ∈ B -> v ∈ vs t) ->
    Exists fun S : List Nat => S.length = B.length /\ (forall i, i ∈ S -> i < t.length) /\
      pick t S = B
  | [], _ => Exists.intro [] (And.intro rfl (And.intro
      (fun (i : Nat) (h : i ∈ ([] : List Nat)) => nomatch h) rfl))
  | v :: B, h => by
    obtain ⟨i, hi, e⟩ := nthV_mem t v (h v (List.Mem.head B))
    obtain ⟨S, hl, hs, hp⟩ := code_pos t B (fun w hw => h w (List.Mem.tail v hw))
    refine ⟨i :: S, congrArg Nat.succ hl, fun j hj => ?_, ?_⟩
    · cases mem_cons_cases hj with
      | inl ej => rw [ej]; exact hi
      | inr hj' => exact hs j hj'
    · show (match nthV t i with
        | some v => v :: pick t S
        | none => pick t S) = v :: B
      rw [e, hp]

end Found.Pnp353

#print axioms Found.Pnp353.nthV
#print axioms Found.Pnp353.pick
#print axioms Found.Pnp353.nthV_mem
#print axioms Found.Pnp353.code_pos
