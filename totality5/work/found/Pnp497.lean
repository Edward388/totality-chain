/-
  T330 piece 497. found/Pnp497 -- the size of the region CNF (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3; the constraints carried into the next level are
  at most 2^k clauses per DNF plus the literals of the path).

  A tree has at most 2^k paths cut at length k (longA_len). So the negated long-path CNFs of the
  untargeted DNFs have at most |Ds| * 2^k + 1 clauses (rcF_len) and the region CNF at most
  |p| + |Ds| * 2^k + 1 (rc_len).
    * litC_len, longA_len, rcF_len, rc_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp488
import found.Pnp475
import lib.Semi
import found.Pnp337
import found.Pnp339
import found.Pnp344
import found.Pnp439
import found.Pnp444
import found.Pnp464
import found.Pnp486

namespace Found.Pnp497

open Found.Pnp337 (DNF negD)
open Found.Pnp339 (DT ct)
open Found.Pnp344 (updL)
open Found.Pnp439 (p2)
open Found.Pnp444 (longA longT)
open Found.Pnp464 (len_app)
open Found.Pnp475 (len_map')
open Found.Pnp486 (cut)
open Found.Pnp488 (litC rcF rcAll)

theorem litC_len : forall p : List (Nat × Bool), (litC p).length = p.length
  | [] => rfl
  | (_, _) :: p => congrArg Nat.succ (litC_len p)

theorem longA_len : forall (T : DT) (k : Nat), (longA T k).length <= p2 k
  | .leaf _, _ => Nat.zero_le _
  | .node _ _ _, 0 => Nat.le_refl 1
  | .node v l r, k + 1 => by
    show ((longA l k).map (List.cons (false, v)) ++ (longA r k).map (List.cons (true, v))).length <= p2 k + p2 k
    rw [len_app, len_map', len_map']
    exact Nat.add_le_add (longA_len l k) (longA_len r k)

theorem rcF_len (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (m : List Bool),
    (rcF k Ds rho p m).length <= Ds.length * p2 k + 1
  | [], _, _, [] => Nat.zero_le _
  | [], _, _, _ :: _ => Nat.le_add_left 1 _
  | _ :: _, _, _, [] => Nat.succ_le_succ (Nat.zero_le _)
  | D :: Ds, rho, p, false :: m => by
    show (negD (longT k (ct D rho)) ++ rcF k Ds rho p m).length <= (Ds.length + 1) * p2 k + 1
    rw [len_app]
    have h1 : (negD (longT k (ct D rho))).length <= p2 k := by
      show ((longA (ct D rho) k).map Found.Pnp337.negT).length <= p2 k
      rw [len_map']
      exact longA_len (ct D rho) k
    have h2 := rcF_len k Ds rho p m
    have e : (Ds.length + 1) * p2 k + 1 = p2 k + (Ds.length * p2 k + 1) := by
      lib_nat
    rw [e]
    exact Nat.add_le_add h1 h2
  | D :: Ds, rho, p, true :: m => by
    have h2 := rcF_len k Ds (updL rho (cut (ct D rho) p).1) (cut (ct D rho) p).2 m
    show (rcF k Ds (updL rho (cut (ct D rho) p).1) (cut (ct D rho) p).2 m).length <= (Ds.length + 1) * p2 k + 1
    have e : (Ds.length + 1) * p2 k + 1 = (Ds.length * p2 k + 1) + p2 k := by lib_nat
    rw [e]
    exact Nat.le_trans h2 (Nat.le_add_right _ _)

/-- The region CNF has at most |p| + |Ds| 2^k + 1 clauses. -/
theorem rc_len (k : Nat) (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (m : List Bool) :
    (rcAll k Ds rho p m).length <= p.length + (Ds.length * p2 k + 1) := by
  show (litC p ++ rcF k Ds rho p m).length <= _
  rw [len_app, litC_len]
  exact Nat.add_le_add_left (rcF_len k Ds rho p m) _

end Found.Pnp497

#print axioms Found.Pnp497.litC_len
#print axioms Found.Pnp497.longA_len
#print axioms Found.Pnp497.rcF_len
#print axioms Found.Pnp497.rc_len
