/-
  T330 piece 716. found/Pnp716 -- soundness of the guess-and-check on a segregator (route (a)-2,
  step (v): the alternating simulation of Paul-Pippenger-Szemeredi-Trotter).

  A segregator is a set J of nodes (J j = true). compJ computes node values from guessed values g on
  J: a node in J takes its guessed value, any other node applies its rule F to the recomputed values
  of its predecessors. A node outside J therefore only recomputes its ancestors outside J, which is
  short when J is a segregator (every node has few ancestors after J is removed). If every guessed
  value on J passes its rule, g j = F j (recomputed predecessors), then the recomputation equals the
  true values comp (Pnp690) at every node (segr_sound). So the alternating check "guess the values
  on J, then for every node of J recompute it from its cone outside J" accepts only the true run.
    * compJ; segr_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp690

namespace Found.Pnp716

open Found.Pnp690 (look comp look_congr)

/-- Values from the guesses g on J, recomputed elsewhere (fuel n covers the nodes below n). -/
def compJ {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α) :
    Nat -> Nat -> α
  | 0, _ => d
  | n + 1, j => match J j with
    | true => g j
    | false => F j (look (compJ d pr F J g n) (pr j))

/-- If every guess on J passes its rule, the recomputed values are the true values. -/
theorem segr_sound {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool)
    (g : Nat -> α) (hpr : forall j i, i ∈ pr j -> i < j)
    (hg : forall n j, J j = true -> j < n + 1 -> g j = F j (look (compJ d pr F J g n) (pr j))) :
    forall n j, j < n -> compJ d pr F J g n j = comp d pr F n j
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    have ih : look (compJ d pr F J g n) (pr j) = look (comp d pr F n) (pr j) :=
      look_congr _ _ (pr j) (fun i hi =>
        segr_sound d pr F J g hpr hg n i (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ h)))
    show (match J j with
      | true => g j
      | false => F j (look (compJ d pr F J g n) (pr j))) = F j (look (comp d pr F n) (pr j))
    cases e : J j with
    | true => show g j = _; rw [hg n j e h, ih]
    | false => show F j _ = _; rw [ih]

end Found.Pnp716

#print axioms Found.Pnp716.segr_sound
