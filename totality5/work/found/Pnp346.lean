/-
  T330 piece 346. found/Pnp346 -- a list of distinct elements of l is no longer than l
  (route W, algorithmic side: ninth piece toward satisfiability of bounded-depth circuits; a block
  of a canonical-tree path has distinct variables of one term, so it is no longer than the term).

  rm a l removes the first occurrence of a from l. If a is in l, rm a l is one shorter (rm_len); an
  element of l other than a stays in rm a l (mem_rm). Hence a list T of pairwise distinct naturals
  all of which lie in l has length at most |l| (dist_len).
    * rm;
    * rm_len, mem_rm, dist_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp345

namespace Found.Pnp346

open Found.Pnp115 (Pw beq_eq beq_self mem_cons_cases)
open Found.Pnp123 (Dist)

/-- Remove the first occurrence of a. -/
def rm (a : Nat) : List Nat -> List Nat
  | [] => []
  | b :: l => match Nat.beq b a with
    | true => l
    | false => b :: rm a l

theorem rm_len (a : Nat) : forall l : List Nat, a ∈ l -> (rm a l).length + 1 = l.length
  | [], h => nomatch h
  | b :: l, h => by
    show (match Nat.beq b a with
      | true => l
      | false => b :: rm a l).length + 1 = l.length + 1
    cases e : Nat.beq b a with
    | true => rfl
    | false =>
      cases mem_cons_cases h with
      | inl ea => rw [ea, beq_self b] at e; cases e
      | inr h' => exact congrArg Nat.succ (rm_len a l h')

theorem mem_rm (a x : Nat) (hx : Not (x = a)) : forall l : List Nat, x ∈ l -> x ∈ rm a l
  | [], h => nomatch h
  | b :: l, h => by
    show x ∈ (match Nat.beq b a with
      | true => l
      | false => b :: rm a l)
    cases e : Nat.beq b a with
    | true =>
      cases mem_cons_cases h with
      | inl xb => exact False.elim (hx (xb.trans (beq_eq b a e)))
      | inr h' => exact h'
    | false =>
      cases mem_cons_cases h with
      | inl xb => rw [xb]; exact List.Mem.head _
      | inr h' => exact List.Mem.tail b (mem_rm a x hx l h')

/-- Pairwise distinct elements of l are at most |l| many. -/
theorem dist_len : forall (T l : List Nat), Dist T -> (forall x, x ∈ T -> x ∈ l) ->
    T.length <= l.length
  | [], _, _, _ => Nat.zero_le _
  | a :: T, l, hd, hm => by
    have ha : a ∈ l := hm a (List.Mem.head T)
    have ih : T.length <= (rm a l).length :=
      dist_len T (rm a l) hd.2 (fun x hx =>
        mem_rm a x (fun e => hd.1 x hx e.symm) l (hm x (List.Mem.tail a hx)))
    rw [← rm_len a l ha]
    exact Nat.succ_le_succ ih

end Found.Pnp346

#print axioms Found.Pnp346.rm
#print axioms Found.Pnp346.rm_len
#print axioms Found.Pnp346.mem_rm
#print axioms Found.Pnp346.dist_len
