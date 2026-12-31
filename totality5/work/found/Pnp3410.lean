/-
  T330 piece 3410. found/Pnp3410 -- H67 route (i), near-linear decider, step (c4g-13b): a counted loop.
  At address o the program pops the counter register K (exit to e when it is empty, else go on to o + 1); the body runs
  from o + 1 to q, where a jump goes back to o. If the body takes any state satisfying Q j to a state satisfying
  Q (j + 1) within c j steps and keeps K, and Q j does not look at K, then from a state with k unary marks in K the loop
  reaches e in a state satisfying Q (j + k) within totC c j k steps (loop_gen). The phases of the decider are run this
  way, one per round.
    * totC, loop_gen.
  CIC dependence: none.
-/
import found.Pnp2869
namespace Found.Pnp3410
set_option autoImplicit false
open Found.Pnp20 (Ins upd nthI)
open Found.Pnp21 (Runs runs_seq)

/-- the step total of k rounds of the loop from round j. -/
def totC (c : Nat -> Nat) : Nat -> Nat -> Nat
  | _, 0 => 1
  | j, k + 1 => 1 + c j + (1 + totC c (j + 1) k)

/-- **the counted loop.** -/
theorem loop_gen (prog : List Ins) (o K e q : Nat) (hp : nthI prog o = some (.pop K e (o + 1) (o + 1)))
    (hj : nthI prog q = some (.jmp o)) (Q : Nat -> (Nat -> List Bool) -> Prop) (c : Nat -> Nat)
    (hQK : forall j x l, Q j x -> Q j (upd x K l))
    (hbody : forall j x, Q j x -> Exists fun n => Exists fun y => n <= c j /\ Runs prog n (o + 1) x q y /\ Q (j + 1) y /\ y K = x K) :
    forall k j x, Q j x -> x K = List.replicate k false ->
      Exists fun n => Exists fun y => n <= totC c j k /\ Runs prog n o x e y /\ Q (j + k) y
  | 0, j, x, hq, hK => ⟨1, x, Nat.le_refl 1, Found.Pnp2869.run1_popE prog o K e (o + 1) (o + 1) hp x hK, hq⟩
  | k + 1, j, x, hq, hK => by
    have r1 := Found.Pnp2869.run1_pop0 prog o K e (o + 1) (o + 1) hp x (List.replicate k false) hK
    have ⟨n, y, hn, R, hy, yK⟩ := hbody j (upd x K (List.replicate k false)) (hQK j x (List.replicate k false) hq)
    have yK' : y K = List.replicate k false := yK.trans (Found.Pnp20.upd_same x K _)
    have ⟨n2, y2, hn2, R2, hy2⟩ := loop_gen prog o K e q hp hj Q c hQK hbody k (j + 1) y hy yK'
    refine ⟨1 + n + (1 + n2), y2, ?_, ?_, ?_⟩
    · exact Nat.add_le_add (Nat.add_le_add_left hn 1) (Nat.add_le_add_left hn2 1)
    · exact runs_seq prog _ _ o q e x y y2
        (runs_seq prog 1 n o (o + 1) q x _ y r1 R) (runs_seq prog 1 n2 q o e y y y2 (Found.Pnp2869.run1_jmp prog q o hj y) R2)
    · have e1 : j + 1 + k = j + (k + 1) := (Nat.add_assoc j 1 k).trans (congrArg (Nat.add j) (Nat.add_comm 1 k))
      rw [<- e1]
      exact hy2

end Found.Pnp3410

#print axioms Found.Pnp3410.loop_gen
