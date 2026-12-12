/-
  T330 piece 15. found/Pnp15 -- the machine-model laws alone do not separate P from NP
  (a barrier for the abstract chain, in the spirit of relativization).

  The laws of a machine model with output (Pnp3.OM: budget monotonicity, output bounded
  by budget plus input, sequential composition) hold for the "all-functions" model,
  whose programs are arbitrary maps on bit strings that run as soon as the budget covers
  the output length. In that model every language is in P, so P = NP there. Hence the
  separation O0o cannot follow from the OM laws together with the tool results Pnp3-Pnp4
  (which hold for every OM): a proof of P != NP must use properties of a concrete model
  (such as the Turing machine of Pnp12-Pnp14) that this model lacks.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp4

namespace Found.Pnp15

open Found.Pnp3
open Found.Pnp4

def runB : Bool -> List Bool -> Option (List Bool)
  | true, y => some y
  | false, _ => none

def runAll (p : List Bool -> List Bool) (t : Nat) (x : List Bool) : Option (List Bool) :=
  runB (Nat.ble (p x).length (t + x.length)) (p x)

theorem runAll_inv (p : List Bool -> List Bool) (t : Nat) (x y : List Bool)
    (h : runAll p t x = some y) : y = p x /\ (p x).length <= t + x.length := by
  have h' : runB (Nat.ble (p x).length (t + x.length)) (p x) = some y := h
  cases hb : Nat.ble (p x).length (t + x.length) with
  | false => rw [hb] at h'; cases h'
  | true =>
    rw [hb] at h'
    exact And.intro (Option.some.inj h').symm (Nat.le_of_ble_eq_true hb)

theorem runAll_of (p : List Bool -> List Bool) (t : Nat) (x : List Bool)
    (h : (p x).length <= t + x.length) : runAll p t x = some (p x) := by
  show runB (Nat.ble (p x).length (t + x.length)) (p x) = some (p x)
  rw [Nat.ble_eq_true_of_le h]
  rfl

theorem budget_comm (s t n : Nat) : s + (t + n) = t + s + n := by
  rw [Nat.add_comm s (t + n), Nat.add_assoc t n s, Nat.add_comm n s, ← Nat.add_assoc]

/-- The all-functions machine model satisfies the OM laws. -/
def OMall : OM where
  Prog := List Bool -> List Bool
  run := runAll
  seq := fun p q x => q (p x)
  fuel_mono := fun p t t' x y h ht => by
    have hi := runAll_inv p t x y h
    rw [hi.1]
    exact runAll_of p t' x (Nat.le_trans hi.2 (Nat.add_le_add_right ht x.length))
  out_le := fun p t x y h => by
    have hi := runAll_inv p t x y h
    rw [hi.1]
    exact hi.2
  seq_run := fun p q t s x y z h1 h2 => by
    have i1 := runAll_inv p t x y h1
    have i2 := runAll_inv q s y z h2
    rw [i2.1, i1.1]
    rw [i1.1] at i2
    apply runAll_of (fun x => q (p x)) (t + s) x
    have hb : (q (p x)).length <= s + (t + x.length) :=
      Nat.le_trans i2.2 (Nat.add_le_add_left i1.2 s)
    rw [budget_comm] at hb
    exact hb

/-- In the all-functions model every language is in P. -/
theorem all_in_P (L : List Bool -> Bool) : InPo OMall L :=
  Exists.intro (fun x => [L x]) (Exists.intro (PE.c 1) (fun x =>
    runAll_of (fun x => [L x]) 1 x (Nat.le_add_right 1 x.length)))

/-- Hence P = NP in that model: no language separates them. -/
theorem no_separation :
    (Exists fun L : List Bool -> Bool => InNPo OMall L /\ (InPo OMall L -> False)) -> False :=
  fun h => Exists.elim h fun L hL => hL.2 (all_in_P L)

end Found.Pnp15

#print axioms Found.Pnp15.runAll_inv
#print axioms Found.Pnp15.runAll_of
#print axioms Found.Pnp15.budget_comm
#print axioms Found.Pnp15.all_in_P
#print axioms Found.Pnp15.no_separation
