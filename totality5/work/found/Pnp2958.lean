/-
  T330 piece 2958. found/Pnp2958 -- cell 3, step C3-7 (s2e-4): running the capped restriction step.
  encT3 n k a s r o is the eight-field state of Pnp2956 for control s, rest r and output o, and fin3 n k s l is the
  control after reading l. After i steps from encT3 n k a s r o the state is
  encT3 n k a (fin3 n k s (tk i r)) (dp i r) (o ++ tx3 n k a s (tk i r)) (run_gT3); in particular |r| steps from the
  start state give the output tx3 n k a .af r (run_full3). The fields stay small: the tag is at most 8 (tg3_le), the
  counter m stays at most n + k (mm3_fin), the counter j grows by at most one a bit (jj3_fin), and each emission has at
  most 4 bits (em3_len), so the output after l is at most 4 |l| bits (tx3_len).
    * encT3, fin3, run_gT3, run_full3, le8, tg3_le, mm3_nx, mm3_fin, jj3_nx, jj3_fin, em3_len, tx3_len.
  CIC dependence: none.
-/
import found.Pnp2957
import found.Pnp2947
namespace Found.Pnp2958
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Pnp2943 (app_assoc'' app_nil'')
open Found.Pnp2947 (tkN dpN tk_full dp_full cc_len)
open Found.Pnp2955 (St3 em3 nx3 tx3)
open Found.Pnp2956

def encT3 (n k : Nat) (a : List Bool) (s : St3) (r o : List Bool) : List Bool :=
  mk8 (tr (tg3 s)) (tr (jj3 s)) (tr (mm3 s)) (tr n) (tr k) a r o

def fin3 (n k : Nat) : St3 -> List Bool -> St3
  | s, [] => s
  | s, b :: l => fin3 n k (nx3 n k s b) l

/-- **i steps of the capped restriction transducer.** -/
theorem run_gT3 (n k : Nat) (a : List Bool) : forall (i : Nat) (s : St3) (r o : List Bool),
    iterL gT3 i (encT3 n k a s r o) = encT3 n k a (fin3 n k s (tk i r)) (dp i r) (o ++ tx3 n k a s (tk i r))
  | 0, s, [], o => by
    show encT3 n k a s [] o = encT3 n k a s [] (o ++ [])
    rw [app_nil'']
  | 0, s, b :: l, o => by
    show encT3 n k a s (b :: l) o = encT3 n k a s (b :: l) (o ++ [])
    rw [app_nil'']
  | i + 1, s, [], o => by
    show iterL gT3 i (gT3 (mk8 (tr (tg3 s)) (tr (jj3 s)) (tr (mm3 s)) (tr n) (tr k) a [] o)) = encT3 n k a s [] (o ++ [])
    rw [gT3_nil]
    have h := run_gT3 n k a i s [] o
    rw [tkN, dpN] at h
    exact h
  | i + 1, s, b :: l, o => by
    show iterL gT3 i (gT3 (mk8 (tr (tg3 s)) (tr (jj3 s)) (tr (mm3 s)) (tr n) (tr k) a (b :: l) o)) =
      encT3 n k a (fin3 n k (nx3 n k s b) (tk i l)) (dp i l) (o ++ (em3 k a s b ++ tx3 n k a (nx3 n k s b) (tk i l)))
    rw [gT3_ok, ← app_assoc'']
    exact run_gT3 n k a i (nx3 n k s b) l (o ++ em3 k a s b)

/-- **The whole run gives the capped restriction transducer's output.** -/
theorem run_full3 (n k : Nat) (a r : List Bool) :
    iterL gT3 r.length (encT3 n k a .af r []) = encT3 n k a (fin3 n k .af r) [] (tx3 n k a .af r) := by
  rw [run_gT3, tk_full, dp_full]
  rfl

theorem le8 (x : Nat) (h : Nat.ble x 8 = true) : x <= 8 := Nat.le_of_ble_eq_true h

theorem tg3_le : forall s : St3, tg3 s <= 8
  | .af => le8 0 rfl
  | .af0 => le8 1 rfl
  | .af1 => le8 2 rfl
  | .af10 => le8 3 rfl
  | .af11 => le8 4 rfl
  | .mdc => le8 5 rfl
  | .afl => le8 6 rfl
  | .vr _ _ => le8 7 rfl
  | .vc _ => le8 8 rfl

theorem mm3_nx (n k : Nat) : forall (s : St3) (b : Bool), mm3 s <= n + k -> mm3 (nx3 n k s b) <= n + k
  | .af, false, _ => Nat.zero_le _
  | .af, true, _ => Nat.zero_le _
  | .af0, false, _ => by
    cases k with
    | zero => exact Nat.le_refl n
    | succ m => exact Nat.le_add_left (m + 1) n
  | .af0, true, _ => Nat.zero_le _
  | .af1, false, _ => Nat.zero_le _
  | .af1, true, _ => Nat.zero_le _
  | .af10, false, _ => Nat.zero_le _
  | .af10, true, _ => Nat.zero_le _
  | .af11, false, _ => Nat.zero_le _
  | .af11, true, _ => Nat.zero_le _
  | .mdc, false, _ => Nat.zero_le _
  | .mdc, true, _ => Nat.zero_le _
  | .afl, false, _ => Nat.zero_le _
  | .afl, true, _ => Nat.zero_le _
  | .vr _ _, false, _ => Nat.zero_le _
  | .vr _ 0, true, _ => Nat.le_add_right n k
  | .vr _ 1, true, _ => Nat.le_add_right n k
  | .vr _ (m + 2), true, h => Nat.le_trans (Nat.le_succ (m + 1)) h
  | .vc 0, false, _ => Nat.zero_le _
  | .vc (_ + 1), false, _ => Nat.zero_le _
  | .vc 0, true, _ => Nat.zero_le _
  | .vc (c + 1), true, h => Nat.le_trans (Nat.le_succ c) h

theorem mm3_fin (n k : Nat) : forall (l : List Bool) (s : St3), mm3 s <= n + k -> mm3 (fin3 n k s l) <= n + k
  | [], _, h => h
  | b :: l, s, h => mm3_fin n k l (nx3 n k s b) (mm3_nx n k s b h)

theorem jj3_nx (n k : Nat) : forall (s : St3) (b : Bool), jj3 (nx3 n k s b) <= jj3 s + 1
  | .af, false => Nat.zero_le _
  | .af, true => Nat.zero_le _
  | .af0, false => by
    cases k with
    | zero => exact Nat.zero_le _
    | succ _ => exact Nat.zero_le _
  | .af0, true => Nat.zero_le _
  | .af1, false => Nat.zero_le _
  | .af1, true => Nat.zero_le _
  | .af10, false => Nat.zero_le _
  | .af10, true => Nat.zero_le _
  | .af11, false => Nat.zero_le _
  | .af11, true => Nat.zero_le _
  | .mdc, false => Nat.zero_le _
  | .mdc, true => Nat.zero_le _
  | .afl, false => Nat.zero_le _
  | .afl, true => Nat.zero_le _
  | .vr _ _, false => Nat.zero_le _
  | .vr _ 0, true => Nat.zero_le _
  | .vr _ 1, true => Nat.zero_le _
  | .vr _ (_ + 2), true => Nat.le_refl _
  | .vc 0, false => Nat.zero_le _
  | .vc (_ + 1), false => Nat.zero_le _
  | .vc 0, true => Nat.zero_le _
  | .vc (_ + 1), true => Nat.zero_le _

theorem jj3_fin (n k : Nat) : forall (l : List Bool) (s : St3), jj3 (fin3 n k s l) <= jj3 s + l.length
  | [], _ => Nat.le_refl _
  | b :: l, s => Nat.le_trans (jj3_fin n k l (nx3 n k s b))
      (Nat.le_trans (Nat.add_le_add_right (jj3_nx n k s b) l.length)
        (Nat.le_of_eq ((Nat.add_assoc (jj3 s) 1 l.length).trans (congrArg (Nat.add (jj3 s)) (Nat.add_comm 1 l.length)))))

theorem em3_len (k : Nat) (a : List Bool) : forall (s : St3) (b : Bool), (em3 k a s b).length <= 4
  | .af, false => Nat.zero_le 4
  | .af, true => Nat.zero_le 4
  | .af0, false => by
    cases k with
    | zero => exact Nat.le_of_ble_eq_true rfl
    | succ _ => exact Nat.zero_le 4
  | .af0, true => Nat.le_of_ble_eq_true rfl
  | .af1, false => Nat.zero_le 4
  | .af1, true => Nat.zero_le 4
  | .af10, false => Nat.le_of_ble_eq_true rfl
  | .af10, true => Nat.le_of_ble_eq_true rfl
  | .af11, false => Nat.le_of_ble_eq_true rfl
  | .af11, true => Nat.le_of_ble_eq_true rfl
  | .mdc, false => Nat.le_of_ble_eq_true rfl
  | .mdc, true => Nat.le_of_ble_eq_true rfl
  | .afl, false => Nat.le_of_ble_eq_true rfl
  | .afl, true => Nat.le_of_ble_eq_true rfl
  | .vr _ 0, false => Nat.zero_le 4
  | .vr _ 0, true => Nat.zero_le 4
  | .vr j 1, false => cc_len a j
  | .vr _ 1, true => Nat.le_of_ble_eq_true rfl
  | .vr _ (_ + 2), true => Nat.zero_le 4
  | .vr j (_ + 2), false => cc_len a j
  | .vc 0, false => Nat.le_of_ble_eq_true rfl
  | .vc (_ + 1), false => Nat.le_of_ble_eq_true rfl
  | .vc 0, true => Nat.zero_le 4
  | .vc (_ + 1), true => Nat.le_of_ble_eq_true rfl

theorem tx3_len (n k : Nat) (a : List Bool) : forall (l : List Bool) (s : St3), (tx3 n k a s l).length <= 4 * l.length
  | [], _ => Nat.le_refl 0
  | b :: l, s => by
    show (em3 k a s b ++ tx3 n k a (nx3 n k s b) l).length <= 4 * l.length + 4
    rw [Found.Pnp2398.len_appG]
    exact Nat.le_trans (Nat.add_le_add (em3_len k a s b) (tx3_len n k a l (nx3 n k s b))) (Nat.le_of_eq (Nat.add_comm 4 _))

end Found.Pnp2958

#print axioms Found.Pnp2958.run_gT3
#print axioms Found.Pnp2958.run_full3
#print axioms Found.Pnp2958.le8
#print axioms Found.Pnp2958.tg3_le
#print axioms Found.Pnp2958.mm3_nx
#print axioms Found.Pnp2958.mm3_fin
#print axioms Found.Pnp2958.jj3_nx
#print axioms Found.Pnp2958.jj3_fin
#print axioms Found.Pnp2958.em3_len
#print axioms Found.Pnp2958.tx3_len
