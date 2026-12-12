/-
  T330 piece 136. found/Pnp136 -- matching decision trees (proof complexity ladder, step 3:
  bounded-depth Frege and the pigeonhole principle).

  A matching decision tree is a leaf labelled true or false, or a query of a pigeon i whose
  children are labelled by the answering holes j, or a query of a hole j whose children are
  labelled by the answering pigeons i (MT and its child lists MTL, a mutual inductive type).
  A branch is the list of pairs met from the root to a leaf, with the label of the leaf. The
  height uses the maximum mx given by Nat.ble. Proved:
    * mx_l, mx_r, mx_lub: the maximum;
    * mem_brsP, mem_brsH: a branch below a query starts with the queried pair of a child;
    * inch_ht: a child is not higher than its list;
    * br_len: every branch is at most as long as the height.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp135

namespace Found.Pnp136

open Found.Pnp65 (ble_false_le)
open Found.Pnp115 (mem_cons_cases)
open Found.Pnp116 (mem_app mem_app_l mem_app_r)
open Found.Pnp118 (ble_le)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp127 (mem_mapL_inv)

def mx (a b : Nat) : Nat := match Nat.ble a b with
  | true => b
  | false => a

theorem mx_l (a b : Nat) : a <= mx a b := by
  cases e : Nat.ble a b with
  | true =>
    show a <= (match Nat.ble a b with | true => b | false => a)
    rw [e]; exact ble_le a b e
  | false =>
    show a <= (match Nat.ble a b with | true => b | false => a)
    rw [e]; exact Nat.le_refl a

theorem mx_r (a b : Nat) : b <= mx a b := by
  cases e : Nat.ble a b with
  | true =>
    show b <= (match Nat.ble a b with | true => b | false => a)
    rw [e]; exact Nat.le_refl b
  | false =>
    show b <= (match Nat.ble a b with | true => b | false => a)
    rw [e]; exact ble_false_le a b e

theorem mx_lub (a b c : Nat) (ha : a <= c) (hb : b <= c) : mx a b <= c := by
  cases e : Nat.ble a b with
  | true =>
    show (match Nat.ble a b with | true => b | false => a) <= c
    rw [e]; exact hb
  | false =>
    show (match Nat.ble a b with | true => b | false => a) <= c
    rw [e]; exact ha

mutual
inductive MT : Type where
  | leaf : Bool -> MT
  | qp : Nat -> MTL -> MT
  | qh : Nat -> MTL -> MT
inductive MTL : Type where
  | nil : MTL
  | cons : Nat -> MT -> MTL -> MTL
end

mutual
def brs : MT -> List (List (Nat × Nat) × Bool)
  | .leaf b => [([], b)]
  | .qp i ch => brsP i ch
  | .qh j ch => brsH j ch
def brsP (i : Nat) : MTL -> List (List (Nat × Nat) × Bool)
  | .nil => []
  | .cons j t rest => mapL (fun x => ((i, j) :: x.1, x.2)) (brs t) ++ brsP i rest
def brsH (j : Nat) : MTL -> List (List (Nat × Nat) × Bool)
  | .nil => []
  | .cons i t rest => mapL (fun x => ((i, j) :: x.1, x.2)) (brs t) ++ brsH j rest
end

mutual
def ht : MT -> Nat
  | .leaf _ => 0
  | .qp _ ch => htL ch + 1
  | .qh _ ch => htL ch + 1
def htL : MTL -> Nat
  | .nil => 0
  | .cons _ t rest => mx (ht t) (htL rest)
end

/-- Child membership. -/
def InCh (a : Nat) (t : MT) : MTL -> Prop
  | .nil => False
  | .cons b u rest => (a = b /\ t = u) \/ InCh a t rest

theorem inch_ht (a : Nat) (t : MT) : forall ch : MTL, InCh a t ch -> ht t <= htL ch
  | .nil, h => nomatch h
  | .cons b u rest, h => by
    cases h with
    | inl e => rw [e.2]; exact mx_l (ht u) (htL rest)
    | inr h2 => exact Nat.le_trans (inch_ht a t rest h2) (mx_r (ht u) (htL rest))

theorem mem_brsP (i : Nat) (x : List (Nat × Nat) × Bool) : forall ch : MTL, x ∈ brsP i ch ->
    Exists fun j => Exists fun t => InCh j t ch /\ Exists fun y => y ∈ brs t /\ x = ((i, j) :: y.1, y.2)
  | .nil, h => nomatch h
  | .cons j t rest, h => by
    cases mem_app x _ _ h with
    | inl a =>
      cases mem_mapL_inv _ x _ a with
      | intro y hy => exact Exists.intro j (Exists.intro t (And.intro (Or.inl (And.intro rfl rfl))
          (Exists.intro y hy)))
    | inr b =>
      cases mem_brsP i x rest b with
      | intro j' hj' =>
        cases hj' with
        | intro t' ht' => exact Exists.intro j' (Exists.intro t' (And.intro (Or.inr ht'.1) ht'.2))

theorem mem_brsH (j : Nat) (x : List (Nat × Nat) × Bool) : forall ch : MTL, x ∈ brsH j ch ->
    Exists fun i => Exists fun t => InCh i t ch /\ Exists fun y => y ∈ brs t /\ x = ((i, j) :: y.1, y.2)
  | .nil, h => nomatch h
  | .cons i t rest, h => by
    cases mem_app x _ _ h with
    | inl a =>
      cases mem_mapL_inv _ x _ a with
      | intro y hy => exact Exists.intro i (Exists.intro t (And.intro (Or.inl (And.intro rfl rfl))
          (Exists.intro y hy)))
    | inr b =>
      cases mem_brsH j x rest b with
      | intro i' hi' =>
        cases hi' with
        | intro t' ht' => exact Exists.intro i' (Exists.intro t' (And.intro (Or.inr ht'.1) ht'.2))

/-- A child's branch extended by the query pair is a branch of the parent. -/
theorem brsP_of (i j : Nat) (t : MT) (y : List (Nat × Nat) × Bool) (hy : y ∈ brs t) :
    forall ch : MTL, InCh j t ch -> ((i, j) :: y.1, y.2) ∈ brsP i ch
  | .nil, h => nomatch h
  | .cons b u rest, h => by
    show ((i, j) :: y.1, y.2) ∈ mapL (fun x => ((i, b) :: x.1, x.2)) (brs u) ++ brsP i rest
    cases h with
    | inl e =>
      rw [<- e.1, <- e.2]
      exact mem_app_l _ _ _ (mem_mapL (fun x => ((i, j) :: x.1, x.2)) y (brs t) hy)
    | inr h2 => exact mem_app_r _ _ _ (brsP_of i j t y hy rest h2)

theorem brsH_of (i j : Nat) (t : MT) (y : List (Nat × Nat) × Bool) (hy : y ∈ brs t) :
    forall ch : MTL, InCh i t ch -> ((i, j) :: y.1, y.2) ∈ brsH j ch
  | .nil, h => nomatch h
  | .cons b u rest, h => by
    show ((i, j) :: y.1, y.2) ∈ mapL (fun x => ((b, j) :: x.1, x.2)) (brs u) ++ brsH j rest
    cases h with
    | inl e =>
      rw [<- e.1, <- e.2]
      exact mem_app_l _ _ _ (mem_mapL (fun x => ((i, j) :: x.1, x.2)) y (brs t) hy)
    | inr h2 => exact mem_app_r _ _ _ (brsH_of i j t y hy rest h2)

mutual
theorem br_len : forall (t : MT) (x : List (Nat × Nat) × Bool), x ∈ brs t -> x.1.length <= ht t
  | .leaf b, x, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact Nat.le_refl 0
    | inr h2 => exact nomatch h2
  | .qp i ch, x, h => brL_len ch x (Or.inl (Exists.intro i h))
  | .qh j ch, x, h => brL_len ch x (Or.inr (Exists.intro j h))
theorem brL_len : forall (ch : MTL) (x : List (Nat × Nat) × Bool),
    ((Exists fun i => x ∈ brsP i ch) \/ (Exists fun j => x ∈ brsH j ch)) -> x.1.length <= htL ch + 1
  | .nil, x, h => by
    cases h with
    | inl a => cases a with | intro _ hi => exact nomatch hi
    | inr b => cases b with | intro _ hj => exact nomatch hj
  | .cons a t rest, x, h => by
    have step : forall (c : Nat × Nat) (hy : Exists fun y => y ∈ brs t /\ x = (c :: y.1, y.2)),
        x.1.length <= mx (ht t) (htL rest) + 1 := by
      intro c hy
      cases hy with
      | intro y hy =>
        rw [hy.2]
        exact Nat.succ_le_succ (Nat.le_trans (br_len t y hy.1) (mx_l (ht t) (htL rest)))
    have hrec : x.1.length <= htL rest + 1 -> x.1.length <= mx (ht t) (htL rest) + 1 := fun q =>
      Nat.le_trans q (Nat.succ_le_succ (mx_r (ht t) (htL rest)))
    cases h with
    | inl hi =>
      cases hi with
      | intro i hi =>
        cases mem_app x _ _ hi with
        | inl a1 =>
          cases mem_mapL_inv _ x _ a1 with
          | intro y hy => exact step (i, a) (Exists.intro y hy)
        | inr b1 => exact hrec (brL_len rest x (Or.inl (Exists.intro i b1)))
    | inr hj =>
      cases hj with
      | intro j hj =>
        cases mem_app x _ _ hj with
        | inl a1 =>
          cases mem_mapL_inv _ x _ a1 with
          | intro y hy => exact step (a, j) (Exists.intro y hy)
        | inr b1 => exact hrec (brL_len rest x (Or.inr (Exists.intro j b1)))
end

end Found.Pnp136

#print axioms Found.Pnp136.mx_l
#print axioms Found.Pnp136.mx_r
#print axioms Found.Pnp136.mx_lub
#print axioms Found.Pnp136.inch_ht
#print axioms Found.Pnp136.mem_brsP
#print axioms Found.Pnp136.mem_brsH
#print axioms Found.Pnp136.brsP_of
#print axioms Found.Pnp136.brsH_of
#print axioms Found.Pnp136.br_len
#print axioms Found.Pnp136.brL_len
