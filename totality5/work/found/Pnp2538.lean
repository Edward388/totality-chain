/-
  T330 piece 2538. found/Pnp2538 -- W37 attack (pp), step 4d: k blocks at once (Tardos-Barrington Lemma 3).
  Walls avoided: as Pnp2526 (W53; Tardos-Barrington 1998 Lemma 3, original checked). Iterating the one-block step of
  Pnp2536 k times: if P is an F_3 character sum in n variables of degree at most d and (d + d) 2^k < s, there are k
  nonempty blocks y_0 .. y_{k-1} (each y_j != 1^s) on chunks of s variables such that P takes the value P(1^n) on
  every input where block j follows eps_j and all other variables are true (blocks).
    * NE, ne_snoc, pow_le, blocks_le, blocks.
  CIC dependence: none.
-/
import found.Pnp2536
namespace Found.Pnp2538
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2469 (sumF)
open Found.Pnp2532 (DegL)
open Found.Pnp2536 (Inv inv_nil step len_app')

/-- Every block is nonempty. -/
def NE (s : Nat) : List (Nat -> Bool) -> Prop
  | [] => True
  | y :: ys => Found.Pnp2468.andB s y = false /\ NE s ys

theorem ne_snoc (s : Nat) (y : Nat -> Bool) (hy : Found.Pnp2468.andB s y = false) : forall ys : List (Nat -> Bool),
    NE s ys -> NE s (ys ++ [y])
  | [], _ => ⟨hy, trivial⟩
  | _ :: ys, h => ⟨h.1, ne_snoc s y hy ys h.2⟩

theorem pow_le : forall (j k : Nat), j <= k -> 2 ^ j <= 2 ^ k
  | j, 0, h => by
    have e : j = 0 := Nat.le_antisymm h (Nat.zero_le _)
    rw [e]; exact Nat.le_refl _
  | j, k + 1, h => by
    cases Nat.lt_or_ge j (k + 1) with
    | inl hl =>
      have t := pow_le j k (Nat.le_of_lt_succ hl)
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.le_trans t (Nat.le_add_right _ _)
    | inr hg =>
      have e : j = k + 1 := Nat.le_antisymm h hg
      rw [e]; exact Nat.le_refl _

theorem blocks_le (n s d k : Nat) (P : List (Prod Z3 (Nat -> Bool))) (hP : DegL n d P) (hs : (d + d) * 2 ^ k < s) :
    forall j : Nat, j <= k -> Exists fun ys : List (Nat -> Bool) =>
      ys.length = j /\ NE s ys /\ Inv n s P (sumF n P (fun _ => true)) ys
  | 0, _ => ⟨[], rfl, trivial, inv_nil n s P⟩
  | j + 1, hj => by
    have ⟨ys, hl, hn, hi⟩ := blocks_le n s d k P hP hs j (Nat.le_of_succ_le hj)
    have hs' : (d + d) * 2 ^ ys.length < s := by
      rw [hl]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (pow_le j k (Nat.le_of_succ_le hj))) hs
    have ⟨y, hy, hi'⟩ := step n s d P _ ys hP hi hs'
    exact ⟨ys ++ [y], by rw [len_app', hl]; rfl, ne_snoc s y hy ys hn, hi'⟩

/-- **k nonempty blocks on which P is constant (Tardos-Barrington Lemma 3).** -/
theorem blocks (n s d k : Nat) (P : List (Prod Z3 (Nat -> Bool))) (hP : DegL n d P) (hs : (d + d) * 2 ^ k < s) :
    Exists fun ys : List (Nat -> Bool) => ys.length = k /\ NE s ys /\ Inv n s P (sumF n P (fun _ => true)) ys :=
  blocks_le n s d k P hP hs k (Nat.le_refl k)

end Found.Pnp2538

#print axioms Found.Pnp2538.ne_snoc
#print axioms Found.Pnp2538.pow_le
#print axioms Found.Pnp2538.blocks_le
#print axioms Found.Pnp2538.blocks
