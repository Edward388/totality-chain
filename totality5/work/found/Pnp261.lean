/-
  T330 piece 261. found/Pnp261 -- reading the first part of a pair is computed on every string
  (route V1: P_RM inside NP_RM, step 1).

  Owf219.cf_fst computes fE only on strings of the form enc x w. Here a step gS on states
  enc a r moves one pair false c from the front of r to the end of a, and leaves every other
  state unchanged; |z| steps from enc [] z give fE z (the first part of Owf219.unE) for every z.
    * key, contS, gS, gS_cont, gS_fix, len_gS, cf_gS;
    * iter_fix, fst_iter, fET, fET_val, cf_fET.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp258

namespace Found.Pnp261

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE unE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp cf_ext cf_id)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf229 (cf_iterG)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf308 (lead cf_lead)
open Found.Pnp238 (len_app' app_assoc')
open Found.Pnp241 (selE sel_le sel_gt tk0)
open Found.Pnp253 (trk)
open Found.Pnp258 (tr_add)

def keyN (r : List Bool) : Nat := lead (tk 1 r) + lead (tk 1 r) + (tk 2 r).length
def contS (s : List Bool) : List Bool := enc (fE s ++ tk 1 (dp 1 (sE s))) (dp 1 (dp 1 (sE s)))
def gS (s : List Bool) : List Bool := selE (selE s (contS s) (keyN (sE s)) 1) s (keyN (sE s)) 2

theorem gS_cont (a : List Bool) (c : Bool) (r : List Bool) : gS (enc a (false :: c :: r)) = enc (a ++ [c]) r := by
  have hk : keyN (sE (enc a (false :: c :: r))) = 2 := by
    rw [sE_enc]
    show lead (false :: tk 0 (c :: r)) + lead (false :: tk 0 (c :: r)) + (false :: c :: tk 0 r).length = 2
    rw [tk0, tk0]
    rfl
  show selE (selE _ (contS (enc a (false :: c :: r))) (keyN (sE (enc a (false :: c :: r)))) 1) _ (keyN (sE (enc a (false :: c :: r)))) 2 = _
  rw [hk, sel_le _ _ 2 2 (Nat.le_refl 2), sel_gt _ _ 2 1 (Nat.lt_succ_self 1)]
  show enc (fE (enc a (false :: c :: r)) ++ tk 1 (dp 1 (sE (enc a (false :: c :: r))))) (dp 1 (dp 1 (sE (enc a (false :: c :: r))))) = _
  rw [fE_enc, sE_enc]
  show enc (a ++ c :: tk 0 r) (dp 0 r) = _
  rw [Found.Pnp240.dp0, tk0]

theorem gS_fix (s : List Bool) (h : keyN (sE s) <= 1 \/ 2 < keyN (sE s)) : gS s = s := by
  show selE (selE s (contS s) (keyN (sE s)) 1) s (keyN (sE s)) 2 = s
  cases h with
  | inl h1 => rw [sel_le _ _ _ 2 (Nat.le_trans h1 (Nat.le_succ 1)), sel_le _ _ _ 1 h1]
  | inr h2 => rw [sel_gt _ _ _ 2 h2]

theorem iter_fix (g : List Bool -> List Bool) (x : List Bool) (h : g x = x) : forall n, iterL g n x = x
  | 0 => rfl
  | n + 1 => by
    show iterL g n (g x) = x
    rw [h]; exact iter_fix g x h n

theorem fst_iter : forall (z a : List Bool) (n : Nat), z.length <= n -> fE (iterL gS n (enc a z)) = a ++ (unE z).1
  | [], a, n, _ => by
    rw [iter_fix gS _ (gS_fix _ (Or.inl (by rw [sE_enc]; exact Nat.zero_le 1))) n, fE_enc]
    exact (Found.Owf125.app_nil' a).symm
  | [false], a, n, _ => by
    rw [iter_fix gS _ (gS_fix _ (Or.inl (by rw [sE_enc]; exact Nat.le_refl 1))) n, fE_enc]
    exact (Found.Owf125.app_nil' a).symm
  | [true], a, n, _ => by
    have hk : 2 < keyN (sE (enc a [true])) := by rw [sE_enc]; exact Nat.lt_succ_self 2
    rw [iter_fix gS _ (gS_fix _ (Or.inr hk)) n, fE_enc]
    exact (Found.Owf125.app_nil' a).symm
  | true :: c :: r, a, n, _ => by
    have hk : 2 < keyN (sE (enc a (true :: c :: r))) := by
      rw [sE_enc]
      show 2 < lead (true :: tk 0 (c :: r)) + lead (true :: tk 0 (c :: r)) + (true :: c :: tk 0 r).length
      rw [tk0, tk0]
      exact Nat.lt_succ_of_le (Nat.le_succ 2)
    rw [iter_fix gS _ (gS_fix _ (Or.inr hk)) n, fE_enc]
    exact (Found.Owf125.app_nil' a).symm
  | false :: c :: r, a, 0, h => absurd h (Nat.not_succ_le_zero _)
  | false :: c :: r, a, n + 1, h => by
    show fE (iterL gS n (gS (enc a (false :: c :: r)))) = _
    rw [gS_cont]
    have hr : r.length <= n := Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ h)
    rw [fst_iter r (a ++ [c]) n hr, app_assoc']
    rfl

theorem len_gS (s : List Bool) (h : IsE s) : (gS s).length <= s.length := by
  have ⟨a, r, he⟩ := h
  rw [he]
  cases r with
  | nil => rw [gS_fix _ (Or.inl (by rw [sE_enc]; exact Nat.zero_le 1))]; exact Nat.le_refl _
  | cons b r =>
    cases r with
    | nil =>
      cases b with
      | false => rw [gS_fix _ (Or.inl (by rw [sE_enc]; exact Nat.le_refl 1))]; exact Nat.le_refl _
      | true => rw [gS_fix _ (Or.inr (by rw [sE_enc]; exact Nat.lt_succ_self 2))]; exact Nat.le_refl _
    | cons c r =>
      cases b with
      | false =>
        rw [gS_cont, enc_len, enc_len, len_app']
        have g : forall x y : Nat, x + 1 + (x + 1) + 2 + y = x + x + 2 + (y + 1 + 1) := fun x y => by lib_nat
        exact Nat.le_of_eq (g _ _)
      | true =>
        have hk : 2 < keyN (sE (enc a (true :: c :: r))) := by
          rw [sE_enc]
          show 2 < lead (true :: tk 0 (c :: r)) + lead (true :: tk 0 (c :: r)) + (true :: c :: tk 0 r).length
          rw [tk0, tk0]
          exact Nat.lt_succ_of_le (Nat.le_succ 2)
        rw [gS_fix _ (Or.inr hk)]; exact Nat.le_refl _

theorem selk (X Y : List Bool) (x k : Nat) : selE X Y x k = X \/ selE X Y x k = Y := by
  cases Nat.lt_or_ge k x with
  | inl h => exact Or.inr (sel_gt X Y x k h)
  | inr h => exact Or.inl (sel_le X Y x k h)

theorem gS_isE (s : List Bool) (h : IsE s) : IsE (gS s) := by
  have ⟨a, r, he⟩ := h
  show IsE (selE (selE s (contS s) (keyN (sE s)) 1) s (keyN (sE s)) 2)
  cases selk (selE s (contS s) (keyN (sE s)) 1) s (keyN (sE s)) 2
  · rename_i h1
    rw [h1]
    cases selk s (contS s) (keyN (sE s)) 1
    · rename_i h2; rw [h2]; exact h
    · rename_i h2; rw [h2]; exact Exists.intro _ (Exists.intro _ rfl)
  · rename_i h1; rw [h1]; exact h

theorem cf_gS : CompF IsE gS := by
  have cA : CompF IsE fE := cf_fst
  have cR : CompF IsE sE := cf_drop
  have d1 : CompF IsE (fun s => dp 1 (sE s)) := cf_dp2 IsE (fun _ => tr 1) sE (cf_one _) cR (fun _ => 1) (fun _ _ => rfl)
  have d2 : CompF IsE (fun s => dp 1 (dp 1 (sE s))) :=
    cf_dp2 IsE (fun _ => tr 1) _ (cf_one _) d1 (fun _ => 1) (fun _ _ => rfl)
  have t1 : CompF IsE (fun s => tk 1 (dp 1 (sE s))) :=
    cf_tk2 IsE (fun _ => tr 1) _ (cf_one _) d1 (fun _ => 1) (fun _ _ => rfl)
  have cC : CompF IsE contS := cf_cons2 IsE _ _ (cf_app2 IsE fE _ cA t1) d2
  have b1 : CompF IsE (fun s => tk 1 (sE s)) := cf_tk2 IsE (fun _ => tr 1) sE (cf_one _) cR (fun _ => 1) (fun _ _ => rfl)
  have b2 : CompF IsE (fun s => tk 2 (sE s)) := cf_tk2 IsE (fun _ => tr 2) sE (trk _ 2) cR (fun _ => 2) (fun _ _ => rfl)
  have l1 : CompF IsE (fun s => tr (lead (tk 1 (sE s)))) :=
    cf_comp IsE (fun _ => True) (fun s => tk 1 (sE s)) (fun y => tr (lead y)) b1 (cf_lead _) (fun _ _ => True.intro)
  have l2 : CompF IsE (fun s => tr (tk 2 (sE s)).length) :=
    cf_comp IsE (fun _ => True) (fun s => tk 2 (sE s)) (fun y => tr y.length) b2 (cf_len _) (fun _ _ => True.intro)
  have cK : CompF IsE (fun s => tr (keyN (sE s))) :=
    cf_ext IsE (fun s => (tr (lead (tk 1 (sE s))) ++ tr (lead (tk 1 (sE s)))) ++ tr (tk 2 (sE s)).length) _
      (cf_app2 IsE _ _ (cf_app2 IsE _ _ l1 l1) l2)
      (fun s _ => by show tr (keyN (sE s)) = _; rw [tr_add, tr_add]; rfl)
  have inner : CompF IsE (fun s => selE s (contS s) (keyN (sE s)) 1) :=
    cf_selS IsE (fun s => s) contS (fun s => keyN (sE s)) (fun _ => 1) (cf_id _) cC cK (cf_one _)
  have outer : CompF IsE (fun s => selE (selE s (contS s) (keyN (sE s)) 1) s (keyN (sE s)) 2) :=
    cf_selS IsE _ (fun s => s) (fun s => keyN (sE s)) (fun _ => 2) inner (cf_id _) cK (trk _ 2)
  exact outer

def fET (z : List Bool) : List Bool := fE (iterL gS z.length (enc [] z))

theorem fET_val (z : List Bool) : fET z = (unE z).1 := fst_iter z [] z.length (Nat.le_refl _)

theorem fET_enc (x w : List Bool) : fET (enc x w) = x := by
  rw [fET_val]
  exact congrArg Prod.fst (Found.Owf219.unE_enc x w)

theorem iter_isE : forall (n : Nat) (s : List Bool), IsE s -> IsE (iterL gS n s) /\ (iterL gS n s).length <= s.length
  | 0, s, h => And.intro h (Nat.le_refl _)
  | n + 1, s, h => by
    have ⟨h1, h2⟩ := iter_isE n (gS s) (gS_isE s h)
    exact And.intro h1 (Nat.le_trans h2 (len_gS s h))

theorem cf_fET : CompF (fun _ => True) fET := by
  have cI : CompF (fun _ => True) (fun z => iterL gS z.length (enc [] z)) := by
    refine cf_iterG (fun _ => True) IsE gS (fun z => enc [] z) (fun z => tr z.length) (fun z => z.length) cf_gS
      (cf_cons2 _ _ _ (cf_nil _) (cf_id _)) (cf_len _) (fun _ _ => rfl) (.add .x (.c 2)) ?_
    intro z _ i _
    have ⟨h1, h2⟩ := iter_isE i (enc [] z) (Exists.intro [] (Exists.intro z rfl))
    refine And.intro h1 (Nat.le_trans h2 (Nat.le_of_eq ?_))
    rw [enc_len]
    show 0 + 0 + 2 + z.length = z.length + 2
    exact Nat.add_comm _ _
  exact cf_comp (fun _ => True) IsE _ fE cI cf_fst (fun z _ => (iter_isE z.length (enc [] z) (Exists.intro [] (Exists.intro z rfl))).1)

end Found.Pnp261

#print axioms Found.Pnp261.gS_cont
#print axioms Found.Pnp261.gS_fix
#print axioms Found.Pnp261.iter_fix
#print axioms Found.Pnp261.fst_iter
#print axioms Found.Pnp261.len_gS
#print axioms Found.Pnp261.selk
#print axioms Found.Pnp261.gS_isE
#print axioms Found.Pnp261.cf_gS
#print axioms Found.Pnp261.fET_val
#print axioms Found.Pnp261.fET_enc
#print axioms Found.Pnp261.iter_isE
#print axioms Found.Pnp261.cf_fET
