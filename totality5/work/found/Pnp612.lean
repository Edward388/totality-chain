/-
  T330 piece 612. found/Pnp612 -- while loops of register programs with any number of rounds
  (route W, algorithmic side: running a step function exponentially many times, as the branching
  search does; the loop tool of Pnp408 without program trees).

  If from every register state with invariant I (k + 1) the program runs from address a back to a
  in at most B steps reaching a state with I k, then from I k it reaches a with I 0 in at most
  B * k steps (loop_runs); if from I 0 it then leaves to the exit e in at most E steps with Q,
  the whole loop runs from a to e in at most B * k + E steps (while_runs). The bound is linear
  in the number of rounds k, which need not be polynomial in the input.
    * loop_runs, while_runs.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp21

namespace Found.Pnp612

open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs runs_seq)

theorem loop_runs (prog : List Ins) (a : Nat) (I : Nat -> (Nat -> List Bool) -> Prop) (B : Nat)
    (hstep : forall k x, I (k + 1) x -> Exists fun y => Exists fun n => I k y /\ Runs prog n a x a y /\ n <= B) :
    forall k x, I k x -> Exists fun y => Exists fun n => I 0 y /\ Runs prog n a x a y /\ n <= B * k
  | 0, x, h => ⟨x, 0, h, ⟨rfl, fun _ => rfl⟩, Nat.zero_le _⟩
  | k + 1, x, h => by
    have ⟨y1, n1, h1, R1, b1⟩ := hstep k x h
    have ⟨y, n, hy, R2, hn⟩ := loop_runs prog a I B hstep k y1 h1
    exact ⟨y, n1 + n, hy, runs_seq prog _ _ a a a x y1 y R1 R2,
      Nat.le_trans (Nat.add_le_add b1 hn) (Nat.le_of_eq (Nat.add_comm B (B * k)))⟩

theorem while_runs (prog : List Ins) (a e : Nat) (I : Nat -> (Nat -> List Bool) -> Prop)
    (Q : (Nat -> List Bool) -> Prop) (B E : Nat)
    (hstep : forall k x, I (k + 1) x -> Exists fun y => Exists fun n => I k y /\ Runs prog n a x a y /\ n <= B)
    (hexit : forall x, I 0 x -> Exists fun y => Exists fun n => Q y /\ Runs prog n a x e y /\ n <= E)
    (k : Nat) (x : Nat -> List Bool) (h : I k x) :
    Exists fun y => Exists fun n => Q y /\ Runs prog n a x e y /\ n <= B * k + E := by
  have ⟨y1, n1, h1, R1, b1⟩ := loop_runs prog a I B hstep k x h
  have ⟨y, n2, hy, R2, b2⟩ := hexit y1 h1
  exact ⟨y, n1 + n2, hy, runs_seq prog _ _ a a e x y1 y R1 R2, Nat.add_le_add b1 b2⟩

end Found.Pnp612

#print axioms Found.Pnp612.loop_runs
#print axioms Found.Pnp612.while_runs
