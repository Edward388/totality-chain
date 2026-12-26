/-
  T330 piece 2947. found/Pnp2947 -- cell 3, step C3-7 (s2c-3): running the transducer step.
  encT k a s r o is the seven-field state of Pnp2945 for control s, rest r and output o, and fin k s l is the control
  after reading l. After i steps from encT k a s r o the state is encT k a (fin k s (tk i r)) (dp i r)
  (o ++ tx k a s (tk i r)) (run_gT); in particular |r| steps from the start state give the output tx k a .af r
  (run_full). The fields stay small: the tag is at most 6 (tg_le), the counter m stays at most k (mm_fin), the counter j
  grows by at most one a bit (jj_fin), each emission has at most 4 bits (em_len), so the output after l is at most
  4 |l| bits (tx_len), and the taken and dropped parts are no longer than the input (tk_len, dp_len).
    * encT, fin, tkN, dpN, run_gT, tk_full, dp_full, run_full, le6, tg_le, mm_nx, mm_fin, jj_nx, jj_fin, sel4, em_len,
      tx_len, tk_len, dp_len.
  CIC dependence: none.
-/
import found.Pnp2946
namespace Found.Pnp2947
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp2943 (St em nx cc tx app_assoc'' app_nil'')
open Found.Pnp2945

def encT (k : Nat) (a : List Bool) (s : St) (r o : List Bool) : List Bool := mkT (tr (tg s)) (tr (jj s)) (tr (mm s)) (tr k) a r o

def fin (k : Nat) : St -> List Bool -> St
  | s, [] => s
  | s, b :: l => fin k (nx k s b) l

theorem tkN : forall i : Nat, tk i [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem dpN : forall i : Nat, dp i [] = []
  | 0 => rfl
  | _ + 1 => rfl

/-- **i steps of the transducer.** -/
theorem run_gT (k : Nat) (a : List Bool) : forall (i : Nat) (s : St) (r o : List Bool),
    iterL gT i (encT k a s r o) = encT k a (fin k s (tk i r)) (dp i r) (o ++ tx k a s (tk i r))
  | 0, s, [], o => by
    show encT k a s [] o = encT k a s [] (o ++ [])
    rw [app_nil'']
  | 0, s, b :: l, o => by
    show encT k a s (b :: l) o = encT k a s (b :: l) (o ++ [])
    rw [app_nil'']
  | i + 1, s, [], o => by
    show iterL gT i (gT (mkT (tr (tg s)) (tr (jj s)) (tr (mm s)) (tr k) a [] o)) = encT k a s [] (o ++ [])
    rw [gT_nil]
    have h := run_gT k a i s [] o
    rw [tkN, dpN] at h
    exact h
  | i + 1, s, b :: l, o => by
    show iterL gT i (gT (mkT (tr (tg s)) (tr (jj s)) (tr (mm s)) (tr k) a (b :: l) o)) =
      encT k a (fin k (nx k s b) (tk i l)) (dp i l) (o ++ (em k a s b ++ tx k a (nx k s b) (tk i l)))
    rw [gT_ok, ← app_assoc'']
    exact run_gT k a i (nx k s b) l (o ++ em k a s b)

theorem tk_full : forall r : List Bool, tk r.length r = r
  | [] => rfl
  | b :: l => congrArg (List.cons b) (tk_full l)

theorem dp_full : forall r : List Bool, dp r.length r = []
  | [] => rfl
  | _ :: l => dp_full l

/-- **The whole run gives the restriction transducer's output.** -/
theorem run_full (k : Nat) (a r : List Bool) :
    iterL gT r.length (encT k a .af r []) = encT k a (fin k .af r) [] (tx k a .af r) := by
  rw [run_gT, tk_full, dp_full]
  rfl

theorem le6 (n : Nat) (h : Nat.ble n 6 = true) : n <= 6 := Nat.le_of_ble_eq_true h

theorem tg_le : forall s : St, tg s <= 6
  | .af => le6 0 rfl
  | .af0 => le6 1 rfl
  | .af1 => le6 2 rfl
  | .af10 => le6 3 rfl
  | .afl => le6 4 rfl
  | .md => le6 5 rfl
  | .vr _ _ => le6 6 rfl

theorem mm_nx (k : Nat) : forall (s : St) (b : Bool), mm s <= k -> mm (nx k s b) <= k
  | .af, false, _ => Nat.zero_le k
  | .af, true, _ => Nat.zero_le k
  | .af0, false, _ => Nat.le_refl k
  | .af0, true, _ => Nat.zero_le k
  | .af1, false, _ => Nat.zero_le k
  | .af1, true, _ => Nat.zero_le k
  | .af10, false, _ => Nat.zero_le k
  | .af10, true, _ => Nat.zero_le k
  | .afl, false, _ => Nat.zero_le k
  | .afl, true, _ => Nat.zero_le k
  | .md, false, _ => Nat.zero_le k
  | .md, true, _ => Nat.zero_le k
  | .vr _ _, false, _ => Nat.zero_le k
  | .vr _ 0, true, _ => Nat.zero_le k
  | .vr _ (m + 1), true, h => Nat.le_trans (Nat.le_succ m) h

theorem mm_fin (k : Nat) : forall (l : List Bool) (s : St), mm s <= k -> mm (fin k s l) <= k
  | [], _, h => h
  | b :: l, s, h => mm_fin k l (nx k s b) (mm_nx k s b h)

theorem jj_nx (k : Nat) : forall (s : St) (b : Bool), jj (nx k s b) <= jj s + 1
  | .af, false => Nat.zero_le _
  | .af, true => Nat.zero_le _
  | .af0, false => Nat.zero_le _
  | .af0, true => Nat.zero_le _
  | .af1, false => Nat.zero_le _
  | .af1, true => Nat.zero_le _
  | .af10, false => Nat.zero_le _
  | .af10, true => Nat.zero_le _
  | .afl, false => Nat.zero_le _
  | .afl, true => Nat.zero_le _
  | .md, false => Nat.zero_le _
  | .md, true => Nat.zero_le _
  | .vr _ _, false => Nat.zero_le _
  | .vr _ 0, true => Nat.le_refl _
  | .vr _ (_ + 1), true => Nat.le_refl _

theorem jj_fin (k : Nat) : forall (l : List Bool) (s : St), jj (fin k s l) <= jj s + l.length
  | [], _ => Nat.le_refl _
  | b :: l, s => Nat.le_trans (jj_fin k l (nx k s b))
      (Nat.le_trans (Nat.add_le_add_right (jj_nx k s b) l.length)
        (Nat.le_of_eq ((Nat.add_assoc (jj s) 1 l.length).trans (congrArg (Nat.add (jj s)) (Nat.add_comm 1 l.length)))))

theorem sel4 (X Y : List Bool) (hX : X.length <= 4) (hY : Y.length <= 4) : forall x : Nat, (selE X Y x 0).length <= 4
  | 0 => by
    rw [sel_le X Y 0 0 (Nat.le_refl 0)]
    exact hX
  | x + 1 => by
    rw [sel_gt X Y (x + 1) 0 (Nat.zero_lt_succ x)]
    exact hY

theorem cc_len (a : List Bool) (j : Nat) : (cc a j).length <= 4 := by
  rw [← ccE_ok]
  exact sel4 [true, false, true, false] [true, false, false, false] (Nat.le_refl 4) (Nat.le_refl 4) _

theorem em_len (k : Nat) (a : List Bool) : forall (s : St) (b : Bool), (em k a s b).length <= 4
  | .af, false => Nat.zero_le 4
  | .af, true => Nat.zero_le 4
  | .af0, false => by
    cases k with
    | zero => exact Nat.le_of_ble_eq_true rfl
    | succ _ => exact Nat.zero_le 4
  | .af0, true => Nat.le_of_ble_eq_true rfl
  | .af1, false => Nat.zero_le 4
  | .af1, true => Nat.le_of_ble_eq_true rfl
  | .af10, false => Nat.le_of_ble_eq_true rfl
  | .af10, true => Nat.le_of_ble_eq_true rfl
  | .afl, false => Nat.le_of_ble_eq_true rfl
  | .afl, true => Nat.le_of_ble_eq_true rfl
  | .md, false => Nat.le_of_ble_eq_true rfl
  | .md, true => Nat.le_of_ble_eq_true rfl
  | .vr _ 0, false => Nat.le_of_ble_eq_true rfl
  | .vr _ 0, true => Nat.le_of_ble_eq_true rfl
  | .vr j 1, false => cc_len a j
  | .vr _ 1, true => Nat.le_of_ble_eq_true rfl
  | .vr _ (_ + 2), true => Nat.zero_le 4
  | .vr j (_ + 2), false => cc_len a j

theorem tx_len (k : Nat) (a : List Bool) : forall (l : List Bool) (s : St), (tx k a s l).length <= 4 * l.length
  | [], _ => Nat.le_refl 0
  | b :: l, s => by
    show (em k a s b ++ tx k a (nx k s b) l).length <= 4 * l.length + 4
    rw [Found.Pnp2398.len_appG]
    exact Nat.le_trans (Nat.add_le_add (em_len k a s b) (tx_len k a l (nx k s b))) (Nat.le_of_eq (Nat.add_comm 4 _))

theorem tk_len : forall (i : Nat) (r : List Bool), (tk i r).length <= r.length
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | i + 1, _ :: l => Nat.succ_le_succ (tk_len i l)

theorem dp_len : forall (i : Nat) (r : List Bool), (dp i r).length <= r.length
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl 0
  | i + 1, _ :: l => Nat.le_trans (dp_len i l) (Nat.le_succ _)

end Found.Pnp2947

#print axioms Found.Pnp2947.tkN
#print axioms Found.Pnp2947.dpN
#print axioms Found.Pnp2947.run_gT
#print axioms Found.Pnp2947.tk_full
#print axioms Found.Pnp2947.dp_full
#print axioms Found.Pnp2947.run_full
#print axioms Found.Pnp2947.le6
#print axioms Found.Pnp2947.tg_le
#print axioms Found.Pnp2947.mm_nx
#print axioms Found.Pnp2947.mm_fin
#print axioms Found.Pnp2947.jj_nx
#print axioms Found.Pnp2947.jj_fin
#print axioms Found.Pnp2947.sel4
#print axioms Found.Pnp2947.cc_len
#print axioms Found.Pnp2947.em_len
#print axioms Found.Pnp2947.tx_len
#print axioms Found.Pnp2947.tk_len
#print axioms Found.Pnp2947.dp_len
