/-
  T330 piece 507. found/Pnp507 -- exhaustive counting over bit lists is the completion count
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the link between
  the counting algorithm of Pnp495, which lists the bit lists BL n, and the tree count of Pnp506,
  which counts completions of a partial assignment).

  optF pre is the partial assignment of a bit list pre (some bit at the positions of pre, none
  after). Appending a bit updates it at position |pre| (optF_snoc). With all positions below N
  assigned, the completion count is one value (cmp_fixed). By induction on m with cmp_splitB at
  position |pre|, the bit lists of length m extending pre that satisfy P are counted by cmp
  (cnt_cmp_gen), so for P respecting pointwise equality
      cntB (P . toF) (BL n) = cmp P n (fun _ => none)          (cnt_cmp).
    * optF, optF_snoc, optF_len, optF_lt, ext_optF, cmp_fixed, ar1, bv_b2n, cnt_cmp_gen, cnt_cmp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp506
import found.Pnp495
import found.Pnp368
import found.Pnp364
import found.Owf140

namespace Found.Pnp507

open Found.Pnp327 (upd)
open Found.Pnp329 (ext)
open Found.Pnp335 (Resp cmp b2n cmp_some cmp_splitB upd_congr)
open Found.Pnp439 (BL)
open Found.Pnp478 (cntB bv)
open Found.Pnp480 (cnt_app cnt_map)
open Found.Pnp481 (toF)

/-- The partial assignment of a bit list. -/
def optF : List Bool -> Nat -> Option Bool
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, w + 1 => optF xs w

theorem optF_snoc : forall (pre : List Bool) (b : Bool) (w : Nat),
    optF (pre ++ [b]) w = upd (optF pre) pre.length b w
  | [], _, 0 => rfl
  | [], _, _ + 1 => rfl
  | _ :: _, _, 0 => rfl
  | _ :: xs, b, w + 1 => optF_snoc xs b w

theorem optF_len : forall pre : List Bool, optF pre pre.length = none
  | [] => rfl
  | _ :: xs => optF_len xs

theorem optF_lt : forall (pre : List Bool) (w : Nat), w < pre.length -> Exists fun b => optF pre w = some b
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, w + 1, h => optF_lt xs w (Nat.lt_of_succ_lt_succ h)

theorem ext_optF : forall (pre : List Bool) (w : Nat), ext (optF pre) w = toF pre w
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, w + 1 => ext_optF xs w

theorem cmp_fixed (P : (Nat -> Bool) -> Bool) : forall (N : Nat) (rho : Nat -> Option Bool),
    (forall w, w < N -> Exists fun b => rho w = some b) -> cmp P N rho = b2n (P (ext rho))
  | 0, _, _ => rfl
  | N + 1, rho, h => by
    obtain ⟨b, hb⟩ := h N (Nat.lt_succ_self N)
    rw [cmp_some P N rho b hb]
    exact cmp_fixed P N rho (fun w hw => h w (Nat.lt_succ_of_lt hw))

theorem ar1 (L m : Nat) : (L + 1) + m = L + (m + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 m]

theorem bv_b2n : forall b : Bool, bv b = b2n b
  | true => rfl
  | false => rfl

theorem cnt_cmp_gen (P : (Nat -> Bool) -> Bool) (hP : Resp P) : forall (m : Nat) (pre : List Bool)
    (rho : Nat -> Option Bool), (forall w, rho w = optF pre w) ->
    cntB (fun as => P (toF (pre ++ as))) (BL m) = cmp P (pre.length + m) rho
  | 0, pre, rho, h => by
    show bv (P (toF (pre ++ []))) + 0 = cmp P (pre.length + 0) rho
    rw [Found.Pnp364.app_nil', Nat.add_zero, Nat.add_zero, bv_b2n,
      cmp_fixed P pre.length rho (fun w hw => by rw [h w]; exact optF_lt pre w hw)]
    exact congrArg b2n (hP _ _ (fun w => by
      show toF pre w = (match rho w with | some b => b | none => false)
      rw [h w]
      exact (ext_optF pre w).symm))
  | m + 1, pre, rho, h => by
    show cntB (fun as => P (toF (pre ++ as)))
        ((BL m).map (List.cons false) ++ (BL m).map (List.cons true)) = _
    rw [cnt_app, cnt_map, cnt_map]
    have key : forall b : Bool,
        cntB (fun a => P (toF (pre ++ b :: a))) (BL m) =
          cmp P (pre.length + (m + 1)) (upd rho pre.length b) := fun b => by
      have e1 : cntB (fun a => P (toF (pre ++ b :: a))) (BL m) =
          cntB (fun as => P (toF ((pre ++ [b]) ++ as))) (BL m) := by
        have e2 : forall as : List Bool, pre ++ (b :: as) = (pre ++ [b]) ++ as :=
          fun as => (Found.Owf140.app_assoc' pre [b] as).symm
        exact Found.Pnp480.cnt_congr _ _ (BL m) (fun as _ => by rw [e2 as])
      rw [e1, cnt_cmp_gen P hP m (pre ++ [b]) (upd rho pre.length b)
        (fun w => (upd_congr rho (optF pre) h pre.length b w).trans (optF_snoc pre b w).symm),
        Found.Pnp368.len_app]
      exact congrArg (fun N => cmp P N (upd rho pre.length b)) (ar1 pre.length m)
    show cntB (fun a => P (toF (pre ++ false :: a))) (BL m) +
        cntB (fun a => P (toF (pre ++ true :: a))) (BL m) = _
    rw [key false, key true]
    have hv : rho pre.length = none := by rw [h]; exact optF_len pre
    have hl : pre.length < pre.length + (m + 1) :=
      Nat.lt_add_of_pos_right (Nat.succ_pos m)
    exact (cmp_splitB P hP (pre.length + (m + 1)) rho pre.length hv hl false).symm

/-- Exhaustive counting over the bit lists of length n is the completion count of the empty
    assignment. -/
theorem cnt_cmp (P : (Nat -> Bool) -> Bool) (hP : Resp P) (n : Nat) :
    cntB (fun as => P (toF as)) (BL n) = cmp P n (fun _ => none) := by
  have h : cntB (fun as => P (toF as)) (BL n) = cmp P (0 + n) (fun _ => none) :=
    cnt_cmp_gen P hP n [] (fun _ => none) (fun _ => rfl)
  rw [Nat.zero_add] at h
  exact h

end Found.Pnp507

#print axioms Found.Pnp507.optF_snoc
#print axioms Found.Pnp507.optF_len
#print axioms Found.Pnp507.optF_lt
#print axioms Found.Pnp507.ext_optF
#print axioms Found.Pnp507.cmp_fixed
#print axioms Found.Pnp507.ar1
#print axioms Found.Pnp507.bv_b2n
#print axioms Found.Pnp507.cnt_cmp_gen
#print axioms Found.Pnp507.cnt_cmp
