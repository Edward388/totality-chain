/-
  T330 piece 690. found/Pnp690 -- an assignment that agrees with every local rule is the computed
  one (route (a)-2, step (v): soundness of the universal check of the PPST alternating simulation).

  Node j of a forward graph computes F j from the values of its predecessors pr j (all smaller than
  j). comp computes all values in order. If a guessed assignment g satisfies every local rule,
  g j = F j (values of g on pr j), then g agrees with the computed values at every node
  (consistent_eq). So an alternating machine that guesses block contents and then, for every block,
  checks the block rule from the guessed predecessor contents, accepts only the true run.
    * look, comp; look_congr, comp_eq, consistent_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
namespace Found.Pnp690

/-- The values at the nodes is, read from g. -/
def look {α : Type} (g : Nat -> α) : List Nat -> List α
  | [] => []
  | i :: is => g i :: look g is

/-- The computed values: node j applies F j to the computed values of its predecessors
    (fuel n covers the nodes below n). -/
def comp {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) : Nat -> Nat -> α
  | 0, _ => d
  | n + 1, j => F j (look (comp d pr F n) (pr j))

theorem look_congr {α : Type} (g h : Nat -> α) : forall is : List Nat, (forall i, i ∈ is -> g i = h i) ->
    look g is = look h is
  | [], _ => rfl
  | i :: is, hgh => by
    show g i :: look g is = h i :: look h is
    rw [hgh i (List.Mem.head is), look_congr g h is (fun i' hi => hgh i' (List.Mem.tail i hi))]

/-- A consistent assignment agrees with comp at every node below n. -/
theorem consistent_eq {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (hg : forall j, g j = F j (look g (pr j))) :
    forall n j, j < n -> g j = comp d pr F n j
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    show g j = F j (look (comp d pr F n) (pr j))
    rw [hg j]
    exact congrArg (F j) (look_congr g (comp d pr F n) (pr j) (fun i hi =>
      consistent_eq d pr F g hpr hg n i (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ h))))

/-- The computed values themselves are consistent below the fuel. -/
theorem comp_eq {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) : forall n m j, j < n -> j < m -> comp d pr F n j = comp d pr F m j
  | 0, _, j, h, _ => absurd h (Nat.not_lt_zero j)
  | _ + 1, 0, j, _, h => absurd h (Nat.not_lt_zero j)
  | n + 1, m + 1, j, hn, hm => by
    show F j (look (comp d pr F n) (pr j)) = F j (look (comp d pr F m) (pr j))
    exact congrArg (F j) (look_congr _ _ (pr j) (fun i hi =>
      comp_eq d pr F hpr n m i (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ hn))
        (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ hm))))

end Found.Pnp690

#print axioms Found.Pnp690.look_congr
#print axioms Found.Pnp690.consistent_eq
#print axioms Found.Pnp690.comp_eq
