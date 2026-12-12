/-
  T330 piece 641. found/Pnp641 -- a rank bounds the depth of a tree (route W, algorithmic side:
  the fuel of the tree loop of Pnp635 from a rank on the computation tree).

  If an invariant I is kept by the children of every inner node satisfying I, and a rank rk drops
  strictly from every such node to each of its children, then the fuel rk x + 1 reaches every leaf
  below a node x satisfying I (fin_rank). With Pnp636 the tree loop then has its value and with
  Pnp635.nd_le at most (rk x + 2) times the leaves steps.
    * AllK;
    * allK_of, fin_rank, fin_rank_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp636

namespace Found.Pnp641

open Found.Pnp636 (AllL FinT fin_le)

/-- A property of every member of a list, as a statement about membership. -/
def AllK {α : Type} (P : α -> Prop) (ys : List α) : Prop := forall y, y ∈ ys -> P y

theorem allK_of {α : Type} (P : α -> Prop) : forall ys : List α, AllK P ys -> AllL P ys
  | [], _ => True.intro
  | y :: ys, h => ⟨h y (List.Mem.head ys), allK_of P ys (fun z hz => h z (List.Mem.tail y hz))⟩

/-- A rank that drops along the children gives enough fuel. -/
theorem fin_rank {α : Type} (lf : α -> Bool) (kids : α -> List α) (I : α -> Prop) (rk : α -> Nat)
    (hI : forall x, I x -> lf x = false -> AllK (fun y => I y /\ rk y < rk x) (kids x)) :
    forall (r : Nat) (x : α), I x -> rk x <= r -> FinT lf kids (r + 1) x
  | 0, x, hx, hr => by
    show (match lf x with | true => True | false => AllL (fun y => FinT lf kids 0 y) (kids x))
    cases e : lf x with
    | true => exact True.intro
    | false =>
      refine allK_of _ (kids x) (fun y hy => ?_)
      have ⟨_, hy2⟩ := hI x hx e y hy
      exact absurd (Nat.lt_of_lt_of_le hy2 hr) (Nat.not_lt_zero _)
  | r + 1, x, hx, hr => by
    show (match lf x with | true => True | false => AllL (fun y => FinT lf kids (r + 1) y) (kids x))
    cases e : lf x with
    | true => exact True.intro
    | false =>
      refine allK_of _ (kids x) (fun y hy => ?_)
      have ⟨hy1, hy2⟩ := hI x hx e y hy
      exact fin_rank lf kids I rk hI r y hy1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hy2 hr))

theorem fin_rank_le {α : Type} (lf : α -> Bool) (kids : α -> List α) (I : α -> Prop) (rk : α -> Nat)
    (hI : forall x, I x -> lf x = false -> AllK (fun y => I y /\ rk y < rk x) (kids x))
    (x : α) (hx : I x) (m : Nat) (hm : rk x + 1 <= m) : FinT lf kids m x :=
  fin_le lf kids (rk x + 1) m x (fin_rank lf kids I rk hI (rk x) x hx (Nat.le_refl _)) hm

end Found.Pnp641

#print axioms Found.Pnp641.allK_of
#print axioms Found.Pnp641.fin_rank
#print axioms Found.Pnp641.fin_rank_le
