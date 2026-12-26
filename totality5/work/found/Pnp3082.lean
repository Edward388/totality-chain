/-
  T330 piece 3082. found/Pnp3082 -- H67 route (i), MagU piece MU3c-18a: the candidate bound of the round loop.
  The count of ones in a list is at most its length (cntL_le), and the answer list of a candidate has one entry per
  seed (ansOf_len). So for the bound BdS m PB (n, q) := n <= m /\ PB q with m at least the number of seeds, every
  candidate (cntL a, q) of usOf satisfies the bound when every candidate point does (hc_usOf), and the candidate
  list is not empty when ys is not (usOf_ne). These discharge the hypotheses hne and hc of cf_loopL (Pnp3081).
    * cntL_le, mapB_len, ansOf_len, BdS, hc_usOf, usOf_ne.
  CIC dependence: none.
-/
import found.Pnp3081
namespace Found.Pnp3082
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3028 (CT)
open Found.Pnp3030 (cntL)
open Found.Pnp3037 (mapB)
open Found.Pnp3061 (ansOf)
open Found.Pnp3065 (usOf)

variable {T : Ty}

theorem cntL_le : forall l : List Bool, cntL l <= l.length
  | [] => Nat.le_refl 0
  | false :: l => by
    show 0 + cntL l <= l.length + 1
    rw [Nat.zero_add]
    exact Nat.le_succ_of_le (cntL_le l)
  | true :: l => by
    show 1 + cntL l <= l.length + 1
    rw [Nat.add_comm]
    exact Nat.succ_le_succ (cntL_le l)

theorem mapB_len (g : List Bool -> Bool) : forall xs : List (List Bool), (mapB g xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (mapB_len g xs)

theorem ansOf_len (qf : List Bool -> List Bool) (c0 : List Bool) (xs : List (List Bool)) (y : List Bool) :
    (ansOf qf c0 xs y).length = xs.length := mapB_len _ xs

/-- the round-loop bound: count at most m, point in PB. -/
def BdS (m : Nat) (PB : Ty.D T -> Prop) (y : Ty.D (CT T)) : Prop := Nat.le y.1 m /\ PB y.2

theorem mem_map_inv {A B : Type} (f : A -> B) (b : B) : forall l : List A, List.Mem b (l.map f) ->
    Exists (fun a => List.Mem a l /\ f a = b)
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact Exists.intro a (And.intro (List.Mem.head l) rfl)
    | tail _ h' => exact Exists.elim (mem_map_inv f b l h') (fun a' ha => Exists.intro a' (And.intro (List.Mem.tail a ha.1) ha.2))

/-- **every candidate satisfies the round-loop bound.** -/
theorem hc_usOf (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (c0 : List Bool) (xs ys : List (List Bool))
    (m : Nat) (hm : xs.length <= m) (PB : Ty.D T -> Prop) (hp : forall y, List.Mem y ys -> PB (pt y)) :
    forall a q, List.Mem (a, q) (usOf qf pt c0 xs ys) -> BdS m PB (cntL a, q) := by
  intro a q h
  match mem_map_inv (fun y => (ansOf qf c0 xs y, pt y)) (a, q) ys h with
  | Exists.intro y hy =>
    have e1 : ansOf qf c0 xs y = a := congrArg Prod.fst hy.2
    have e2 : pt y = q := congrArg Prod.snd hy.2
    exact And.intro (Nat.le_trans (cntL_le a) (by rw [← e1, ansOf_len]; exact hm)) (e2 ▸ hp y hy.1)

/-- **the candidate list is not empty when ys is not.** -/
theorem usOf_ne (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (c0 : List Bool) (xs ys : List (List Bool))
    (h : ys ≠ []) : usOf qf pt c0 xs ys ≠ [] := by
  cases ys with
  | nil => exact absurd rfl h
  | cons y ys => exact fun e => nomatch e

end Found.Pnp3082

#print axioms Found.Pnp3082.cntL_le
#print axioms Found.Pnp3082.mapB_len
#print axioms Found.Pnp3082.ansOf_len
#print axioms Found.Pnp3082.mem_map_inv
#print axioms Found.Pnp3082.hc_usOf
#print axioms Found.Pnp3082.usOf_ne
