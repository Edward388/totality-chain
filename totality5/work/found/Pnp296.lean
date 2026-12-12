/-
  T330 piece 296. found/Pnp296 -- the CNF family for any depth and width (route W, step W4c (2)).

  Pnp294.lx_cnf with the depth T and the width W1 + 1 free: for every T >= Tz T0 |x| and every
  W1 >= T + 2 the answer L x is the satisfiability of the CNF with depth T and width W1 + 1
  (lx_cnfG). The succinct description (Pnp297-) takes T = 2^(L-1) and W1 + 1 = 2^L - 1, so its range
  checks are bit patterns.
    * lx_cnfG.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp294

namespace Found.Pnp296

open Found.Pnp3 (pe)
open Found.Pnp7 (nthd leftC)
open Found.Pnp8 (cnfv)
open Found.Pnp10 (runW Conf)
open Found.Pnp20 (Ins)
open Found.Pnp43
open Found.Pnp44 (TCk tmStep tmRun lay Inside simulate runW_ext)
open Found.Pnp54 (stepE)
open Found.Pnp56 (mach code code_len)
open Found.Pnp58 (startT start_inv)
open Found.Pnp59 (inpR)
open Found.Pnp280 (DecT)
open Found.Pnp287 (AnyTrue AllIn fullA cook_levin_any any_congr)
open Found.Pnp288 (ShiftR LeftOK shift_run)
open Found.Pnp290 (Closed GoodQ all_leftOK)
open Found.Pnp291 (PT decT_clamp closed_pt_clamp)
open Found.Pnp292 (RD dec_loop)
open Found.Pnp293 (run_pad fixLen_len)
open Found.Pnp294 (pinAll pinAll_to pinAll_of pos_run start_blank cell_false DC MZ c0 d0 Tz jsZ lay_bit lt_add2)

theorem lx_cnfG (D : List Ins) (T0 : Nat -> Nat) (L : List Bool -> Bool) (hD : DecT D T0 L) (x : List Bool)
    (T W1 : Nat) (hTz : Tz T0 x.length <= T) (hWT : T + 2 <= W1) :
    L x = true <-> Exists fun s => cnfv s (fullA (rule (MZ D)) (K (MZ D)) (W1 + 1) T
      (jsZ D) (pinAll (lay (MZ D) (d0 D x)) (K (MZ D)) (W1 + 1))) = true := by
  -- names
  have hW : (PT (DC D)).length <= (DC D).length + 3 := Nat.le_of_eq (Found.Pnp286.len_app3 _ _ _ (DC D))
  have hcl : Closed (PT (DC D)) := closed_pt_clamp D
  have h0 : 0 < (PT (DC D)).length := Nat.lt_of_lt_of_le (Nat.zero_lt_succ ((DC D).length + 2))
    (Nat.le_of_eq (Found.Pnp286.len_app3 _ _ _ (DC D)).symm)
  have hinv := start_inv (RD (DC D)) (inpR x)
  have hg : GoodQ (PT (DC D)) ((DC D).length + 3) (c0 D x) := Or.inl (Exists.intro 0 (And.intro h0 rfl))
  -- the padded run is the run, and never moves left from cell 0
  have hpad : forall t, tmRun (MZ D) t (c0 D x) = tmRun (mach (PT (DC D)) (RD (DC D)) ((DC D).length + 3)) t (c0 D x) :=
    run_pad (PT (DC D)) (RD (DC D)) ((DC D).length + 3) hW hcl (c0 D x) hinv hg
  have hleft : forall t, LeftOK (MZ D) (tmRun (MZ D) t (c0 D x)) := fun t => by
    rw [hpad t]
    exact all_leftOK (PT (DC D)) (RD (DC D)) ((DC D).length + 3) hW hcl h0 (inpR x) t
  have hsh : forall t, ShiftR (tmRun (MZ D) t (c0 D x)) (tmRun (MZ D) t (d0 D x)) := fun t =>
    shift_run (MZ D) (c0 D x) (d0 D x) (And.intro rfl (And.intro rfl (fun _ _ => rfl))) t (fun s _ => hleft s)
  -- the tableau follows the shifted run
  have hxT : x.length <= T := Nat.le_trans (Nat.le_add_left x.length _) hTz
  have hin : Inside (MZ D) (W1 + 1) T (d0 D x) := fun t ht =>
    Exists.intro (tmRun (MZ D) t (c0 D x)).pos (And.intro (hsh t).1
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_le_of_lt
        (Nat.le_trans (pos_run (MZ D) (c0 D x) t) (Nat.le_of_eq (Nat.zero_add t))) ht) 2)
        (Nat.le_trans hWT (Nat.le_succ W1))))
  have htW : forall i, i < (MZ D).k + 1 -> (d0 D x).tape (W1 + 1) i = false := fun i _ =>
    start_blank (RD (DC D)) x W1 i (Nat.le_trans (Nat.add_le_add_right hxT 2) hWT)
  have hq : (d0 D x).q.length = (MZ D).m := code_len _ 0
  have hnext : forall a s, ((MZ D).next a s).length = (MZ D).m := fun a s => fixLen_len _ _
  have hsim := simulate (MZ D) (W1 + 1) T (d0 D x) hin htW hq hnext T (Nat.lt_succ_self T)
  -- the answer at time T
  have ⟨K0, hK0, hdec⟩ := dec_loop (DC D) T0 L (decT_clamp D T0 L hD) x
  have hT : K0 <= T := Nat.le_trans (Nat.le_trans hK0 (Nat.le_add_right _ _)) hTz
  have hd := hdec T hT
  have hcT : tmRun (MZ D) T (c0 D x) = tmRun (mach (PT (DC D)) (RD (DC D)) ((DC D).length + 3)) T
      (TCk.mk (startT (RD (DC D)) (inpR x)) 0 (code ((DC D).length + 3) 0)) := hpad T
  let e := tmRun (MZ D) T (d0 D x)
  have hepos : e.pos = (tmRun (MZ D) T (c0 D x)).pos + 1 := (hsh T).1
  have heq : e.q = (tmRun (MZ D) T (c0 D x)).q := (hsh T).2.1
  have hB : (DC D).length + 3 < (MZ D).m := Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  have ans : AnyTrue (lay (MZ D) e) (jsZ D) <-> L x = true := by
    have b1 := lay_bit (MZ D) e 1 _ hB
    have b2 := lay_bit (MZ D) e 2 _ hB
    rw [heq, hcT, hd.2] at b1 b2
    rw [hepos, hcT] at b1 b2
    show (lay (MZ D) e 1 ((DC D).length + 3 + 2) = true \/ (lay (MZ D) e 2 ((DC D).length + 3 + 2) = true \/ False)) <-> _
    rw [b1, b2]
    cases hd.1 with
    | inl h =>
      rw [h]
      exact Iff.intro (fun h' => Or.elim h' (fun h1 => h1) (fun h2 => Or.elim h2 (fun h3 => Bool.noConfusion (show false = true from h3)) False.elim))
        (fun h' => Or.inl h')
    | inr h =>
      rw [h]
      exact Iff.intro (fun h' => Or.elim h' (fun h1 => Bool.noConfusion (show false = true from h1)) (fun h2 => Or.elim h2 (fun h3 => h3) False.elim))
        (fun h' => Or.inr (Or.inl h'))
  -- the places js lie in the tableau
  have hk : 0 < K (MZ D) := Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_add2 (MZ D).m (MZ D).k)
  have h0W : 0 < W1 := Nat.lt_of_lt_of_le (Nat.zero_lt_succ (T + 1)) hWT
  have hbeq : Nat.beq (W1 + 1) 1 = false := by
    cases W1 with
    | zero => exact absurd h0W (Nat.lt_irrefl 0)
    | succ w => rfl
  have hjs : AllIn (W1 + 1) (K (MZ D)) (jsZ D) :=
    And.intro (Nat.succ_lt_succ (Nat.zero_lt_succ W1)) (And.intro (lt_add2 (MZ D).m (MZ D).k)
      (And.intro (Nat.succ_lt_succ (Nat.succ_lt_succ h0W)) (And.intro (lt_add2 (MZ D).m (MZ D).k) True.intro)))
  have hblank : forall b, b < K (MZ D) -> lay (MZ D) (d0 D x) (W1 + 1) b = false := fun b hb => by
    show cellK (MZ D) (Nat.beq (W1 + 1) 1) (d0 D x).q ((d0 D x).tape (W1 + 1)) b = false
    rw [hbeq]
    exact cell_false (MZ D) (d0 D x).q ((d0 D x).tape (W1 + 1)) htW b hb
  have cl := cook_levin_any (rule (MZ D)) (K (MZ D)) (W1 + 1) T hk (jsZ D) hjs
    (pinAll (lay (MZ D) (d0 D x)) (K (MZ D)) (W1 + 1))
  apply Iff.intro
  · intro hL
    apply cl.2
    refine Exists.intro (lay (MZ D) (d0 D x)) (And.intro hblank (And.intro
      (pinAll_of _ _ _ (W1 + 1) (fun _ _ _ _ => rfl)) ?_))
    exact any_congr (W1 + 1) (K (MZ D)) _ _ (fun j hj b hb => (hsim j hj b hb).symm) (jsZ D) hjs (ans.2 hL)
  · intro hs
    have ⟨c', _, hp, ha⟩ := cl.1 hs
    have hag := pinAll_to c' _ _ (W1 + 1) hp
    have hr := runW_ext (MZ D) (W1 + 1) c' (lay (MZ D) (d0 D x)) hag T
    exact ans.1 (any_congr (W1 + 1) (K (MZ D)) _ _
      (fun j hj b hb => (hr j hj b hb).trans (hsim j hj b hb)) (jsZ D) hjs ha)

end Found.Pnp296

#print axioms Found.Pnp296.lx_cnfG
