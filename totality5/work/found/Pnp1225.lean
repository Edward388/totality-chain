/-
  T330 piece 1225. found/Pnp1225 -- the in-degree sum of one page of the block graph (route (a)-2,
  step (vii), PNP_MAP note 91 progress 24, step S5 of the PPST segregator theorem, the counting half:
  let R X Y be a Boolean relation on blocks below M (an arc X -> Y of one page) with the PPST
  property: if R W Y, R X Y, R X Z, W < X and Y < Z cannot all hold (a block that is a predecessor
  of two blocks is the first predecessor of the earlier one). Then the numbers of predecessors of the
  blocks below M add up to at most 2M (indeg_sum): each block has at most one predecessor that is the
  first one, and each block X is a later predecessor of at most one block).

  exB, Pb; cnt_sum, sum_swap, exB_true, exB_of, cnt_le1, ib_split, ex4, cnt_split, sum_le, sum_one, and_l,
  and_r, not_t, first_le1, later_le1, indeg_sum.
    * exB, Pb; sum_swap, cnt_le1, first_le1, later_le1, indeg_sum.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1223
import found.Pnp737
import lib.Semi

namespace Found.Pnp1225

open Found.Pnp677 (sumF)
open Found.Pnp678 (sum_congr sumF_add)
open Found.Pnp1223 (ib cntB)

/-- Some W below n has p W. -/
def exB (p : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | n + 1 => exB p n || p n

theorem cnt_sum (p : Nat -> Bool) : forall M, cntB p M = sumF (fun X => ib (p X)) M
  | 0 => rfl
  | M + 1 => by
    show cntB p M + ib (p M) = sumF (fun X => ib (p X)) M + ib (p M)
    rw [cnt_sum p M]

theorem sum_swap (F : Nat -> Nat -> Nat) (m : Nat) : forall n,
    sumF (fun y => sumF (fun x => F x y) m) n = sumF (fun x => sumF (fun y => F x y) n) m
  | 0 => by
    show 0 = sumF (fun x => 0) m
    exact (zeroS m).symm
  | n + 1 => by
    show sumF (fun y => sumF (fun x => F x y) m) n + sumF (fun x => F x n) m =
      sumF (fun x => sumF (fun y => F x y) n + F x n) m
    rw [sum_swap F m n, sumF_add]
where zeroS : forall m, sumF (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by show sumF (fun _ => 0) m + 0 = 0; rw [zeroS m]

theorem exB_true (p : Nat -> Bool) : forall n, exB p n = true -> Exists fun W => W < n /\ p W = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    cases e : p n with
    | true => exact ⟨n, Nat.lt_succ_self n, e⟩
    | false =>
      have h' : (exB p n || p n) = true := h
      rw [e] at h'
      have h'' : exB p n = true := by cases ex : exB p n with
        | true => rfl
        | false => rw [ex] at h'; exact Bool.noConfusion h'
      obtain ⟨W, hW, hp⟩ := exB_true p n h''
      exact ⟨W, Nat.lt_succ_of_lt hW, hp⟩

theorem exB_of (p : Nat -> Bool) (W : Nat) (hp : p W = true) : forall n, W < n -> exB p n = true
  | 0, h => absurd h (Nat.not_lt_zero W)
  | n + 1, h => by
    show (exB p n || p n) = true
    cases Found.Pnp737.lt_succ_cases' W n h with
    | inl l => rw [exB_of p W hp n l]; rfl
    | inr e => rw [<- e, hp]; cases exB p W <;> rfl

theorem cnt_le1 (q : Nat -> Bool) (hq : forall X1 X2, q X1 = true -> q X2 = true -> X1 < X2 -> False) :
    forall M, cntB q M <= 1 /\ (cntB q M = 1 -> exB q M = true)
  | 0 => ⟨Nat.zero_le 1, fun h => Nat.noConfusion h⟩
  | M + 1 => by
    obtain ⟨h1, h2⟩ := cnt_le1 q hq M
    cases e : q M with
    | false =>
      show cntB q M + ib (q M) <= 1 /\ (cntB q M + ib (q M) = 1 -> (exB q M || q M) = true)
      rw [e]
      refine ⟨h1, fun k => ?_⟩
      rw [h2 k]; rfl
    | true =>
      show cntB q M + ib (q M) <= 1 /\ (cntB q M + ib (q M) = 1 -> (exB q M || q M) = true)
      rw [e]
      refine ⟨?_, fun _ => by cases exB q M <;> rfl⟩
      cases ex : exB q M with
      | true =>
        obtain ⟨W, hW, hqW⟩ := exB_true q M ex
        exact absurd (hq W M hqW e hW) (fun x => x)
      | false =>
        cases Found.Pnp737.le_succ_cases _ 0 h1 with
        | inl z => exact Nat.succ_le_succ z
        | inr o => rw [h2 o] at ex; exact Bool.noConfusion ex

theorem ib_split (a b : Bool) : ib a <= ib (a && !b) + ib b := by
  cases a with
  | false => exact Nat.zero_le _
  | true => cases b with
    | false => exact Nat.le_refl 1
    | true => exact Nat.le_refl 1

theorem ex4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by lib_nat

theorem cnt_split (r q : Nat -> Bool) : forall M, cntB r M <= cntB (fun X => r X && !(q X)) M + cntB q M
  | 0 => Nat.le_refl 0
  | M + 1 => by
    show cntB r M + ib (r M) <= cntB (fun X => r X && !(q X)) M + ib (r M && !(q M)) + (cntB q M + ib (q M))
    rw [ex4]
    exact Nat.add_le_add (cnt_split r q M) (ib_split (r M) (q M))

theorem sum_le (f g : Nat -> Nat) (h : forall i, f i <= g i) : forall M, sumF f M <= sumF g M
  | 0 => Nat.le_refl 0
  | M + 1 => Nat.add_le_add (sum_le f g h M) (h M)

theorem sum_one (f : Nat -> Nat) (h : forall i, f i <= 1) : forall M, sumF f M <= M
  | 0 => Nat.le_refl 0
  | M + 1 => Nat.add_le_add (sum_one f h M) (h M)

/-- X is a later (not first) predecessor of Y. -/
def Pb (R : Nat -> Nat -> Bool) (X Y : Nat) : Bool := R X Y && exB (fun W => R W Y) X

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem not_t (b : Bool) (h : (!b) = true) (h2 : b = true) : False := by
  rw [h2] at h; exact Bool.noConfusion h

theorem first_le1 (R : Nat -> Nat -> Bool) (Y : Nat) (M : Nat) :
    cntB (fun X => R X Y && !(Pb R X Y)) M <= 1 :=
  (cnt_le1 _ (fun X1 X2 h1 h2 hl => not_t _ (and_r _ _ h2)
    (show (R X2 Y && exB (fun W => R W Y) X2) = true by
      rw [and_l _ _ h2]
      exact exB_of _ X1 (and_l _ _ h1) X2 hl)) M).1

theorem later_le1 (R : Nat -> Nat -> Bool)
    (hc : forall W X Y Z, R W Y = true -> R X Y = true -> R X Z = true -> W < X -> Y < Z -> False)
    (X M : Nat) : cntB (fun Y => Pb R X Y) M <= 1 :=
  (cnt_le1 _ (fun Y1 Y2 h1 h2 hl => match exB_true _ X (and_r _ _ h1) with
    | ⟨W, hW, hR⟩ => hc W X Y1 Y2 hR (and_l _ _ h1) (and_l _ _ h2) hW hl) M).1

/-- The in-degrees of one page add up to at most 2M. -/
theorem indeg_sum (R : Nat -> Nat -> Bool)
    (hc : forall W X Y Z, R W Y = true -> R X Y = true -> R X Z = true -> W < X -> Y < Z -> False)
    (M : Nat) : sumF (fun Y => cntB (fun X => R X Y) M) M <= M + M := by
  have h1 : sumF (fun Y => cntB (fun X => R X Y) M) M <= sumF (fun Y => 1 + cntB (fun X => Pb R X Y) M) M :=
    sum_le _ _ (fun Y => Nat.le_trans (cnt_split (fun X => R X Y) (fun X => Pb R X Y) M)
      (Nat.add_le_add_right (first_le1 R Y M) _)) M
  have h2 : sumF (fun Y => 1 + cntB (fun X => Pb R X Y) M) M =
      sumF (fun _ => 1) M + sumF (fun Y => sumF (fun X => ib (Pb R X Y)) M) M := by
    rw [<- sumF_add]
    exact sum_congr M (fun Y => by rw [cnt_sum])
  have h3 : sumF (fun Y => sumF (fun X => ib (Pb R X Y)) M) M <= M := by
    rw [sum_swap (fun X Y => ib (Pb R X Y)) M M]
    exact sum_one _ (fun X => by
      show sumF (fun Y => ib (Pb R X Y)) M <= 1
      rw [<- cnt_sum]
      exact later_le1 R hc X M) M
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.add_le_add (sum_one _ (fun _ => Nat.le_refl 1) M) h3)

end Found.Pnp1225
#print axioms Found.Pnp1225.cnt_sum
#print axioms Found.Pnp1225.sum_swap
#print axioms Found.Pnp1225.exB_true
#print axioms Found.Pnp1225.exB_of
#print axioms Found.Pnp1225.cnt_le1
#print axioms Found.Pnp1225.ib_split
#print axioms Found.Pnp1225.ex4
#print axioms Found.Pnp1225.cnt_split
#print axioms Found.Pnp1225.sum_le
#print axioms Found.Pnp1225.sum_one
#print axioms Found.Pnp1225.and_l
#print axioms Found.Pnp1225.and_r
#print axioms Found.Pnp1225.not_t
#print axioms Found.Pnp1225.first_le1
#print axioms Found.Pnp1225.later_le1
#print axioms Found.Pnp1225.indeg_sum
