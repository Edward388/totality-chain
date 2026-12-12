/-
  T330 piece 756. found/Pnp756 -- the true guess passes every check (route (a)-2, step (v):
  completeness of the PPST check, the converse of Pnp755.full_sound).

  Guess the true skeleton skT and the true values v2 on J. Then every recomputed value is the true
  one (compJ_true, by Pnp752.F2_true), so every block of J passes its local rule and every skeleton
  entry matches (full_complete). Together with full_sound: the run of the program is accepted by
  the check exactly through its true skeleton and values.
    * compJ_true, full_complete.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp755

namespace Found.Pnp756

open Found.Pnp20 (Ins Cfg)
open Found.Pnp57 (ProgOK)
open Found.Pnp690 (look look_congr)
open Found.Pnp716 (compJ)
open Found.Pnp740 (skT)
open Found.Pnp741 (prH prH_lt)
open Found.Pnp752 (V2 F2 v2 F2_true)
open Found.Pnp755 (uJ)

theorem compJ_true (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k : Nat) (hok : ProgOK p k) (d : V2)
    (J : Nat -> Bool) : forall n j, j < n ->
      compJ d (prH b k (skT p b c k)) (F2 p b c k (skT p b c k)) J (v2 p b c k) n j = v2 p b c k j
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    show (match J j with
      | true => v2 p b c k j
      | false => F2 p b c k (skT p b c k) j (look (compJ d (prH b k (skT p b c k)) (F2 p b c k (skT p b c k)) J
          (v2 p b c k) n) (prH b k (skT p b c k) j))) = v2 p b c k j
    cases J j with
    | true => rfl
    | false =>
      show F2 p b c k (skT p b c k) j _ = _
      rw [look_congr _ (v2 p b c k) _ (fun i hi => compJ_true p b hb c k hok d J n i
        (Nat.lt_of_lt_of_le (prH_lt b k _ j i hi) (Nat.le_of_lt_succ h)))]
      exact (F2_true p b hb c k hok j).symm

/-- The true skeleton and the true values on J pass every check. -/
theorem full_complete (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k : Nat) (hok : ProgOK p k) (d : V2)
    (J : Nat -> Bool) :
    (forall j, J j = true -> v2 p b c k j = F2 p b c k (skT p b c k) j
      (look (uJ d (prH b k (skT p b c k)) (F2 p b c k (skT p b c k)) J (v2 p b c k)) (prH b k (skT p b c k) j))) /\
    (forall j, skT p b c k (j + 1) = (uJ d (prH b k (skT p b c k)) (F2 p b c k (skT p b c k)) J (v2 p b c k) j).2) := by
  have hu : forall j, uJ d (prH b k (skT p b c k)) (F2 p b c k (skT p b c k)) J (v2 p b c k) j = v2 p b c k j :=
    fun j => compJ_true p b hb c k hok d J (j + 1) j (Nat.lt_succ_self j)
  refine And.intro (fun j _ => ?_) (fun j => by rw [hu j]; rfl)
  rw [look_congr _ (v2 p b c k) _ (fun i _ => hu i)]
  exact F2_true p b hb c k hok j

end Found.Pnp756

#print axioms Found.Pnp756.compJ_true
#print axioms Found.Pnp756.full_complete
