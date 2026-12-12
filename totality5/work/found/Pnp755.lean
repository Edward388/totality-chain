/-
  T330 piece 755. found/Pnp755 -- the guess on a segregator together with the skeleton check
  (route (a)-2, steps (v)-(v'): soundness of the whole PPST check).

  The existential player guesses a skeleton H and values g on a set J of blocks; every other block
  is recomputed from its predecessors under H (Pnp716.compJ; uJ j uses fuel j + 1). The universal
  player checks, for every block j: if j is in J, its guess passes the local rule F2 under H from
  the recomputed predecessors; and H (j + 1) is the skeleton entry of the recomputed value of j.
  With H 0 the true first entry, every check passing forces H to be the true skeleton and every
  recomputed value to be the true one (full_sound). compJ does not depend on the fuel beyond the
  block (compJ_eq).
    * uJ; compJ_eq, full_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp753
import found.Pnp716

namespace Found.Pnp755

open Found.Pnp20 (Ins Cfg)
open Found.Pnp57 (ProgOK)
open Found.Pnp690 (look comp look_congr)
open Found.Pnp716 (compJ segr_sound)
open Found.Pnp737 (diag comp_diag)
open Found.Pnp740 (skT)
open Found.Pnp741 (prH prH_lt)
open Found.Pnp752 (V2 F2 v2)
open Found.Pnp753 (check_sound)

theorem compJ_eq {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) : forall n m j, j < n -> j < m -> compJ d pr F J g n j = compJ d pr F J g m j
  | 0, _, j, h, _ => absurd h (Nat.not_lt_zero j)
  | _ + 1, 0, j, _, h => absurd h (Nat.not_lt_zero j)
  | n + 1, m + 1, j, hn, hm => by
    show (match J j with | true => g j | false => F j (look (compJ d pr F J g n) (pr j))) =
      (match J j with | true => g j | false => F j (look (compJ d pr F J g m) (pr j)))
    rw [look_congr _ (compJ d pr F J g m) (pr j) (fun i hi =>
      compJ_eq d pr F J g hpr n m i (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ hn))
        (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ hm)))]

/-- The recomputed value of block j. -/
def uJ {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α) (j : Nat) : α :=
  compJ d pr F J g (j + 1) j

/-- Guessed skeleton and segregator values that pass every universal check give the true run. -/
theorem full_sound (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k : Nat) (hok : ProgOK p k) (d : V2)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hJ : forall j, J j = true -> g j = F2 p b c k H j (look (uJ d (prH b k H) (F2 p b c k H) J g) (prH b k H j)))
    (hS : forall j, H (j + 1) = (uJ d (prH b k H) (F2 p b c k H) J g j).2)
    (h0 : H 0 = skT p b c k 0) :
    forall j, H j = skT p b c k j /\ uJ d (prH b k H) (F2 p b c k H) J g j = v2 p b c k j := by
  have hpr : forall j i, i ∈ prH b k H j -> i < j := fun j i hi => prH_lt b k H j i hi
  have hg : forall n j, J j = true -> j < n + 1 ->
      g j = F2 p b c k H j (look (compJ d (prH b k H) (F2 p b c k H) J g n) (prH b k H j)) := by
    intro n j hj hjn
    rw [hJ j hj]
    exact congrArg (F2 p b c k H j) (look_congr _ _ _ (fun i hi =>
      compJ_eq d _ _ J g hpr (i + 1) n i (Nat.lt_succ_self i)
        (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ hjn))))
  have hd : forall j, uJ d (prH b k H) (F2 p b c k H) J g j = diag d (prH b k H) (F2 p b c k H) j :=
    fun j => segr_sound d _ _ J g hpr hg (j + 1) j (Nat.lt_succ_self j)
  have cs := check_sound p b hb c k hok (diag d (prH b k H) (F2 p b c k H)) H
    (fun j => comp_diag d _ _ hpr j) h0 (fun j => by rw [hS j, hd j])
  intro j
  refine And.intro ((cs j).1 j (Nat.le_refl j)) ?_
  rw [hd j]
  exact (cs (j + 1)).2 j (Nat.lt_succ_self j)

end Found.Pnp755

#print axioms Found.Pnp755.compJ_eq
#print axioms Found.Pnp755.full_sound
