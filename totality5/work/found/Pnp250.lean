/-
  T330 piece 250. found/Pnp250 -- iterating the interpreted step on its code (route W, W3 step
  U2 (e1)).

  For a well-formed program (Pnp245.WF P R) with R <= |rs| and |encP P| < |rs|, the invariant
  is kept by every step, the coded register list grows by at most 2 per step, and iterating
  Pnp249.stepS i times on SE pc P rs gives the coded state after i steps of Pnp239.runD.
    * upd_len: |encR (updL rs r v)| + 2|nthR rs r| = |encR rs| + 2|v|;
    * Inv, step_keeps, step_lr;
    * run_inv: after i steps the invariant holds and |encR rs_i| <= |encR rs| + 2i;
    * iter_run: iterL stepS i (SE pc P rs) = SE pc_i P rs_i.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp249
import found.Owf140
import found.Owf117
import lib.Semi

namespace Found.Pnp250

open Found.Pnp20 (Ins nthI)
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL)
open Found.Pnp238 (encP)
open Found.Pnp239 (St nthR updL popD execD stepD runD)
open Found.Pnp243 (encR)
open Found.Pnp245 (WF Tgt step_inv)
open Found.Pnp246 (SE)
open Found.Pnp249 (stepS stepS_val)

theorem assoc3 (c a x : Nat) : (c + a) + x = c + (a + x) := by lib_nat

theorem swap4 (v w l : Nat) : (v + v + 2 + l) + (w + w) = (w + w + 2 + l) + (v + v) := by lib_nat

theorem upd_len (v : List Bool) : forall (rs : List (List Bool)) (r : Nat), r < rs.length ->
    (encR (updL rs r v)).length + ((nthR rs r).length + (nthR rs r).length) =
      (encR rs).length + (v.length + v.length)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | w :: rs, 0, _ => by
    show (enc v (encR rs)).length + (w.length + w.length) = (enc w (encR rs)).length + (v.length + v.length)
    rw [enc_len, enc_len]
    exact swap4 _ _ _
  | w :: rs, r + 1, h => by
    show (enc w (encR (updL rs r v))).length + ((nthR rs r).length + (nthR rs r).length) =
      (enc w (encR rs)).length + (v.length + v.length)
    rw [enc_len, enc_len, assoc3, upd_len v rs r (Nat.lt_of_succ_lt_succ h), <- assoc3]

def Inv (P : List Ins) (R : Nat) (s : St) : Prop :=
  WF P R /\ R <= s.2.length /\ s.1 <= P.length /\ (encP P).length < s.2.length

theorem step_keeps (P : List Ins) (R : Nat) (s : St) (h : Inv P R s) : Inv P R (stepD P s) := by
  have ⟨hw, hR, hpc, hl⟩ := h
  have ⟨h1, h2⟩ := step_inv P R hw s hpc hR
  refine And.intro hw (And.intro ?_ (And.intro h1 ?_))
  · rw [h2]; exact hR
  · rw [h2]; exact hl

theorem tail_lr (rs : List (List Bool)) (r : Nat) (hr : r < rs.length) (b : Bool) (t : List Bool)
    (hc : nthR rs r = b :: t) : (encR (updL rs r t)).length <= (encR rs).length + 2 := by
  have e := upd_len t rs r hr
  rw [hc] at e
  have h1 : (encR (updL rs r t)).length + (t.length + t.length) <=
      (encR (updL rs r t)).length + ((b :: t).length + (b :: t).length) :=
    Nat.add_le_add_left (Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _)) _
  exact Nat.le_trans (Found.Owf117.cancel_r _ _ _ (Nat.le_trans h1 (Nat.le_of_eq e))) (Nat.le_add_right _ _)

theorem push_lr (rs : List (List Bool)) (r : Nat) (hr : r < rs.length) (b : Bool) :
    (encR (updL rs r (b :: nthR rs r))).length <= (encR rs).length + 2 := by
  have e := upd_len (b :: nthR rs r) rs r hr
  have e2 : (encR rs).length + ((nthR rs r).length + 1 + ((nthR rs r).length + 1)) =
      ((encR rs).length + 2) + ((nthR rs r).length + (nthR rs r).length) := by
    have g : forall a n : Nat, a + (n + 1 + (n + 1)) = (a + 2) + (n + n) := fun a n => by lib_nat
    exact g _ _
  exact Found.Owf117.cancel_r _ _ _ (Nat.le_of_eq (e.trans e2))

theorem step_lr (P : List Ins) (R : Nat) (s : St) (h : Inv P R s) :
    (encR (stepD P s).2).length <= (encR s.2).length + 2 := by
  have ⟨hw, hR, _, _⟩ := h
  cases s with
  | mk pc rs =>
    show (encR (execD (pc, rs) (nthI P pc)).2).length <= (encR rs).length + 2
    cases hn : nthI P pc with
    | none => exact Nat.le_add_right _ _
    | some i =>
      have ht := hw pc i hn
      cases i with
      | push r b => exact push_lr rs r (Nat.lt_of_lt_of_le ht hR) b
      | pop r e z o =>
        have hr : r < rs.length := Nat.lt_of_lt_of_le ht.1 hR
        show (encR (popD rs r e z o (nthR rs r)).2).length <= _
        cases hc : nthR rs r with
        | nil => exact Nat.le_add_right _ _
        | cons b t =>
          cases b with
          | false => exact tail_lr rs r hr false t hc
          | true => exact tail_lr rs r hr true t hc
      | jmp l => exact Nat.le_add_right _ _

theorem add2 (a i : Nat) : a + 2 + (i + i) = a + ((i + 1) + (i + 1)) := by lib_nat

theorem run_inv (P : List Ins) (R : Nat) : forall (i : Nat) (s : St), Inv P R s ->
    Inv P R (runD P i s) /\ (encR (runD P i s).2).length <= (encR s.2).length + (i + i)
  | 0, _, h => And.intro h (Nat.le_refl _)
  | i + 1, s, h => by
    have ⟨h1, h2⟩ := run_inv P R i (stepD P s) (step_keeps P R s h)
    refine And.intro h1 ?_
    show (encR (runD P i (stepD P s)).2).length <= _
    refine Nat.le_trans h2 ?_
    rw [<- add2]
    exact Nat.add_le_add_right (step_lr P R s h) _

theorem iter_run (P : List Ins) (R : Nat) : forall (i : Nat) (s : St), Inv P R s ->
    iterL stepS i (SE s.1 P s.2) = SE (runD P i s).1 P (runD P i s).2
  | 0, _, _ => rfl
  | i + 1, s, h => by
    have ⟨_, _, hpc, hl⟩ := h
    show iterL stepS i (stepS (SE s.1 P s.2)) = SE (runD P i (stepD P s)).1 P (runD P i (stepD P s)).2
    rw [stepS_val s.1 P s.2 hpc hl]
    exact iter_run P R i (stepD P s) (step_keeps P R s h)

end Found.Pnp250

#print axioms Found.Pnp250.assoc3
#print axioms Found.Pnp250.swap4
#print axioms Found.Pnp250.upd_len
#print axioms Found.Pnp250.step_keeps
#print axioms Found.Pnp250.tail_lr
#print axioms Found.Pnp250.push_lr
#print axioms Found.Pnp250.step_lr
#print axioms Found.Pnp250.add2
#print axioms Found.Pnp250.run_inv
#print axioms Found.Pnp250.iter_run
