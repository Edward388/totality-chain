/-
  T330 piece 422. found/Pnp422 -- counting the satisfying completions with a decision tree
  (route W, algorithmic side: the counting step of satisfiability for bounded-depth circuits).

  When a decision tree T computes P on every total assignment extending a partial assignment rho,
  the number of completions of rho (on the variables below n) that satisfy P is read off the tree:
  a 1-leaf reached with the free variables still open counts 2^(free), a 0-leaf counts 0, and a
  query of a free variable adds the counts of the two branches (dtCnt). The count takes one
  recursive call per node of the tree, so a circuit that becomes a tree of height h under rho is
  counted on that subcube in at most 2^(h+1) calls instead of 2^(free).
    * VarsDT, leafCnt, brCnt, dtCnt, nodes, mx, ht;
    * eval_t, eval_f, dt_count (dtCnt = Pnp335.cmp), le_mx_l, le_mx_r, pow2_mono,
      nodes_le (fewer than 2^(h+1) nodes for height h).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp339
import found.Pnp335

namespace Found.Pnp422

open Found.Pnp327 (upd free upd_same)
open Found.Pnp329 (ext)
open Found.Pnp335 (cmp Resp Ext ext_of_upd ext_some cmp_all cmp_zero cmp_split)
open Found.Pnp339 (DT evalDT)

/-- Every queried variable is below n. -/
def VarsDT (n : Nat) : DT -> Prop
  | .leaf _ => True
  | .node v l t => v < n /\ VarsDT n l /\ VarsDT n t

def leafCnt (n : Nat) (rho : Nat -> Option Bool) : Bool -> Nat
  | true => 2 ^ free rho n
  | false => 0

def brCnt (c0 c1 : (Nat -> Option Bool) -> Nat) (rho : Nat -> Option Bool) (v : Nat) : Option Bool -> Nat
  | some true => c1 rho
  | some false => c0 rho
  | none => c1 (upd rho v true) + c0 (upd rho v false)

/-- The count of satisfying completions read off a decision tree. -/
def dtCnt (n : Nat) : DT -> (Nat -> Option Bool) -> Nat
  | .leaf b, rho => leafCnt n rho b
  | .node v l t, rho => brCnt (dtCnt n l) (dtCnt n t) rho v (rho v)

/-- The number of nodes. -/
def nodes : DT -> Nat
  | .leaf _ => 1
  | .node _ l t => nodes l + nodes t + 1

/-- The maximum, by structural recursion. -/
def mx : Nat -> Nat -> Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => mx a b + 1

/-- The height. -/
def ht : DT -> Nat
  | .leaf _ => 0
  | .node _ l t => mx (ht l) (ht t) + 1

theorem eval_t (a : Nat -> Bool) (v : Nat) (l t : DT) (h : a v = true) : evalDT a (.node v l t) = evalDT a t := by
  show (match a v with | true => evalDT a t | false => evalDT a l) = evalDT a t
  rw [h]

theorem eval_f (a : Nat -> Bool) (v : Nat) (l t : DT) (h : a v = false) : evalDT a (.node v l t) = evalDT a l := by
  show (match a v with | true => evalDT a t | false => evalDT a l) = evalDT a l
  rw [h]

/-- The tree count equals the number of satisfying completions. -/
theorem dt_count (P : (Nat -> Bool) -> Bool) (hP : Resp P) (n : Nat) : forall (T : DT) (rho : Nat -> Option Bool),
    VarsDT n T -> (forall r, Ext rho r -> P (ext r) = evalDT (ext r) T) -> dtCnt n T rho = cmp P n rho
  | .leaf true, rho, _, H => (cmp_all P n rho (fun r hr => H r hr)).symm
  | .leaf false, rho, _, H => (cmp_zero P n rho (fun r hr => H r hr)).symm
  | .node v l t, rho, hv, H => by
    show brCnt (dtCnt n l) (dtCnt n t) rho v (rho v) = _
    cases e : rho v with
    | some b =>
      cases b with
      | true =>
        exact dt_count P hP n t rho hv.2.2 (fun r hr =>
          (H r hr).trans (eval_t _ v l t (ext_some r v true (hr v true e))))
      | false =>
        exact dt_count P hP n l rho hv.2.1 (fun r hr =>
          (H r hr).trans (eval_f _ v l t (ext_some r v false (hr v false e))))
    | none =>
      show dtCnt n t (upd rho v true) + dtCnt n l (upd rho v false) = _
      rw [cmp_split P hP n rho v e hv.1,
        dt_count P hP n t (upd rho v true) hv.2.2 (fun r hr =>
          (H r (ext_of_upd rho r v true e hr)).trans
            (eval_t _ v l t (ext_some r v true (hr v true (upd_same rho v true))))),
        dt_count P hP n l (upd rho v false) hv.2.1 (fun r hr =>
          (H r (ext_of_upd rho r v false e hr)).trans
            (eval_f _ v l t (ext_some r v false (hr v false (upd_same rho v false)))))]

theorem le_mx_l : forall a b : Nat, a <= mx a b
  | 0, _ => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl _
  | a + 1, b + 1 => Nat.succ_le_succ (le_mx_l a b)

theorem le_mx_r : forall a b : Nat, b <= mx a b
  | 0, _ => Nat.le_refl _
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (le_mx_r a b)

theorem pow2_mono (a b : Nat) (h : a <= b) : 2 ^ a <= 2 ^ b :=
  Found.Owf17.pow_mono_exp 2 (Nat.le_succ 1) a b h

/-- A tree of height h has fewer than 2^(h+1) nodes. -/
theorem nodes_le : forall T : DT, nodes T + 1 <= 2 ^ (ht T + 1)
  | .leaf _ => Nat.le_refl 2
  | .node _ l t => by
    have hl := Nat.le_trans (nodes_le l) (pow2_mono _ _ (Nat.succ_le_succ (le_mx_l (ht l) (ht t))))
    have ht' := Nat.le_trans (nodes_le t) (pow2_mono _ _ (Nat.succ_le_succ (le_mx_r (ht l) (ht t))))
    show nodes l + nodes t + 1 + 1 <= 2 ^ (mx (ht l) (ht t) + 1) * 2
    rw [Found.Pnp335.dbl]
    refine Nat.le_trans ?_ (Nat.add_le_add hl ht')
    exact Nat.le_of_eq (congrArg Nat.succ (Nat.succ_add (nodes l) (nodes t)).symm)

end Found.Pnp422

#print axioms Found.Pnp422.eval_t
#print axioms Found.Pnp422.eval_f
#print axioms Found.Pnp422.dt_count
#print axioms Found.Pnp422.le_mx_l
#print axioms Found.Pnp422.le_mx_r
#print axioms Found.Pnp422.pow2_mono
#print axioms Found.Pnp422.nodes_le
