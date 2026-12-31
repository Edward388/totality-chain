/-
  T330 piece 3135. found/Pnp3135 -- H67 route (i), MagU piece MU3c-28b-6b: reversing an encoded list of strings by one
  program. The round loop keeps its points newest first, so the query needs the order turned around. The step gL moves
  the first entry of the second part of a pair onto the front of the first part, and does nothing when the second
  part is empty (gL_cons, gL_nil; chosen by the length of the second part). Started on enc [] (cList id xs), |z| steps
  give enc (cList id (rvL xs [])) [] (iterRL, as |xs| <= |cList id xs|), every intermediate state keeps the total
  length of the two parts (iter_invL), so the iteration is one program (cf_revCL) whose value is the encoded reversed
  list (revCL_val: cList id (revL xs)).
    * rvL, rvL_eq, app_assocL, app_nilL, gL, cf_gL, gL_cons, gL_nil, len_cl_le, iterRL, iter_invL, revCL, cf_revCL,
      revCL_val.
  CIC dependence: none.
-/
import found.Pnp3133
import found.Pnp2184
import found.Pnp3108
namespace Found.Pnp3135
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_mono cf_id)
open Found.Owf274 (cf_cons2)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3108 (revL)
open Found.Pnp3127 (cf_c)
open Found.Pnp3131 (le_enc)
open Found.Pnp3133 (two_le)

/-- reverse onto an accumulator. -/
def rvL : List (List Bool) -> List (List Bool) -> List (List Bool)
  | [], acc => acc
  | x :: xs, acc => rvL xs (x :: acc)

theorem app_assocL : forall (a b c : List (List Bool)), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assocL a b c)

theorem rvL_eq : forall (xs acc : List (List Bool)), rvL xs acc = revL xs ++ acc
  | [], _ => rfl
  | x :: xs, acc => by
    show rvL xs (x :: acc) = (revL xs ++ [x]) ++ acc
    rw [rvL_eq xs (x :: acc), app_assocL]
    rfl

theorem app_nilL : forall a : List (List Bool), a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (List.cons x) (app_nilL a)

/-- move one entry across, or stop. -/
def gL (s : List Bool) : List Bool := selE s (enc (enc (fET (sET s)) (fET s)) (sET (sET s))) (sET s).length 0

theorem cf_gL : CompF (fun _ => True) gL :=
  Found.Pnp1010.cf_sel _ (fun s => s) (fun s => enc (enc (fET (sET s)) (fET s)) (sET (sET s))) (fun s => (sET s).length)
    (fun _ => 0) (cf_id _)
    (cf_cons2 _ _ _ (cf_cons2 _ _ _ (cf_c sET fET cf_sET cf_fET) cf_fET) (cf_c sET sET cf_sET cf_sET))
    (cf_c sET (fun z => tr z.length) cf_sET (Found.Owf222.cf_len _)) (Found.Pnp271.cf_const _ (tr 0))

theorem gL_cons (A x R : List Bool) : gL (enc A (enc x R)) = enc (enc x A) R := by
  unfold gL
  rw [sET_enc, sel_gt _ _ _ _ (by rw [enc_len]; exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (two_le _ _))]
  rw [sET_enc, fET_enc, fET_enc]

theorem gL_nil (A : List Bool) : gL (enc A []) = enc A [] := by
  unfold gL
  rw [sET_enc]
  exact sel_le _ _ _ _ (Nat.le_refl 0)

theorem len_cl_le : forall xs : List (List Bool), xs.length <= (cList (fun y => y) xs).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    show xs.length + 1 <= (enc x (cList (fun y => y) xs)).length
    rw [enc_len]
    exact Nat.le_trans (Nat.succ_le_succ (len_cl_le xs))
      (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ 1)) (Nat.add_le_add (Nat.le_trans (Nat.le_succ 1) (two_le _ 0)) (Nat.le_refl _)))

theorem iterRL : forall (xs acc : List (List Bool)) (n : Nat), xs.length <= n ->
    iterL gL n (enc (cList (fun y => y) acc) (cList (fun y => y) xs)) = enc (cList (fun y => y) (rvL xs acc)) []
  | [], acc, n, _ => Found.Pnp261.iter_fix gL _ (gL_nil _) n
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: xs, acc, n + 1, h => by
    show iterL gL n (gL (enc (cList (fun y => y) acc) (enc x (cList (fun y => y) xs)))) = _
    rw [gL_cons]
    exact iterRL xs (x :: acc) n (Nat.le_of_succ_le_succ h)

theorem sum_mv (x A R : Nat) : (x + x + 2 + A) + R = A + (x + x + 2 + R) := by lib_nat

theorem iter_invL : forall (i : Nat) (acc xs : List (List Bool)), Exists fun acc' : List (List Bool) =>
    Exists fun xs' : List (List Bool) =>
    iterL gL i (enc (cList (fun y => y) acc) (cList (fun y => y) xs)) = enc (cList (fun y => y) acc') (cList (fun y => y) xs') /\
    (cList (fun y => y) acc').length + (cList (fun y => y) xs').length =
      (cList (fun y => y) acc).length + (cList (fun y => y) xs).length
  | 0, acc, xs => ⟨acc, xs, rfl, rfl⟩
  | i + 1, acc, [] => by
    show Exists fun acc' => Exists fun xs' => iterL gL i (gL (enc (cList (fun y => y) acc) [])) = _ /\ _
    rw [gL_nil]
    exact iter_invL i acc []
  | i + 1, acc, x :: xs => by
    show Exists fun acc' => Exists fun xs' =>
      iterL gL i (gL (enc (cList (fun y => y) acc) (enc x (cList (fun y => y) xs)))) = _ /\ _
    rw [gL_cons]
    match iter_invL i (x :: acc) xs with
    | ⟨a', r', h1, h2⟩ =>
      refine ⟨a', r', h1, h2.trans ?_⟩
      show (enc x (cList (fun y => y) acc)).length + (cList (fun y => y) xs).length =
        (cList (fun y => y) acc).length + (enc x (cList (fun y => y) xs)).length
      rw [enc_len, enc_len]
      exact sum_mv _ _ _

/-- inputs: an encoded list. -/
def IsCL (z : List Bool) : Prop := Exists fun xs : List (List Bool) => z = cList (fun y => y) xs

/-- the reversed list. -/
def revCL (z : List Bool) : List Bool := fET (iterL gL z.length (enc [] z))

theorem bnd (a r : Nat) : a + a + 2 + r <= (r + a) + (r + a) + 2 := by
  have e : (r + a) + (r + a) + 2 = (a + a + 2 + r) + r := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem cf_revCL : CompF IsCL revCL := by
  have cI : CompF IsCL (fun z => iterL gL z.length (enc [] z)) := by
    refine Found.Owf229.cf_iterG IsCL (fun _ => True) gL (fun z => enc [] z) (fun z => tr z.length) (fun z => z.length) cf_gL
      (cf_cons2 _ _ _ (Found.Owf222.cf_nil _) (cf_id _)) (Found.Owf222.cf_len _) (fun _ _ => rfl)
      (.add (.add .x .x) (.c 2)) ?_
    intro z hz i _
    match hz with
    | ⟨xs, e⟩ =>
      refine ⟨True.intro, ?_⟩
      match iter_invL i [] xs with
      | ⟨a', r', h1, h2⟩ =>
        have h1' : iterL gL i (enc [] z) = enc (cList (fun y => y) a') (cList (fun y => y) r') := by rw [e]; exact h1
        rw [h1', enc_len]
        show (cList (fun y => y) a').length + (cList (fun y => y) a').length + 2 + (cList (fun y => y) r').length <=
          z.length + z.length + 2
        have hz2 : z.length = (cList (fun y => y) r').length + (cList (fun y => y) a').length := by
          rw [e, Nat.add_comm, h2]
          exact (Nat.zero_add _).symm
        rw [hz2]
        exact bnd _ _
  exact cf_comp IsCL (fun _ => True) _ fET cI cf_fET (fun _ _ => True.intro)

/-- **the program reverses the encoded list.** -/
theorem revCL_val (xs : List (List Bool)) : revCL (cList (fun y => y) xs) = cList (fun y => y) (revL xs) := by
  unfold revCL
  rw [show enc [] (cList (fun y => y) xs) = enc (cList (fun y => y) []) (cList (fun y => y) xs) from rfl,
    iterRL xs [] _ (len_cl_le xs), fET_enc, rvL_eq, app_nilL]

end Found.Pnp3135

#print axioms Found.Pnp3135.app_assocL
#print axioms Found.Pnp3135.rvL_eq
#print axioms Found.Pnp3135.app_nilL
#print axioms Found.Pnp3135.cf_gL
#print axioms Found.Pnp3135.gL_cons
#print axioms Found.Pnp3135.gL_nil
#print axioms Found.Pnp3135.len_cl_le
#print axioms Found.Pnp3135.iterRL
#print axioms Found.Pnp3135.sum_mv
#print axioms Found.Pnp3135.iter_invL
#print axioms Found.Pnp3135.bnd
#print axioms Found.Pnp3135.cf_revCL
#print axioms Found.Pnp3135.revCL_val
