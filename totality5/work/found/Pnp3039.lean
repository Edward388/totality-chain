/-
  T330 piece 3039. found/Pnp3039 -- H67 route (i), MagU piece MU2c1: value bounds (VB) for the count term cntT.
  Every accumulator of the count of true answers is at most the number of entries read (cntL_le), so a count step
  in any state with accumulator at most |tl| stays below W once 6 (|tl| + 1) + 2 <= W and 8 <= W (stc_vb). With the
  generic list invariant (rec_inv) this gives VB W (cntT l) (vb_cnt), and with tsz_of_VB (Pnp3001) a size bound for the
  count in the round of the uniform decider.
    * cntL_le, stc_vb, vb_cnt.
  CIC dependence: none.
-/
import found.Pnp3030
import found.Pnp3004
namespace Found.Pnp3039
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (lrec_congr)
open Found.Pnp2999 (cvN_le cvB_le)
open Found.Pnp3001 (VB)
open Found.Pnp3030 (cntL stC cntT den_stC lrec_cnt den_cntT)

theorem cntL_le : forall l : List Bool, cntL l <= l.length
  | [] => Nat.le_refl 0
  | true :: l => by
    show 1 + cntL l <= l.length + 1
    rw [Nat.add_comm]; exact Nat.succ_le_succ (cntL_le l)
  | false :: l => by
    show 0 + cntL l <= l.length + 1
    rw [Nat.zero_add]; exact Nat.le_succ_of_le (cntL_le l)

variable {G : List Ty} (W : Nat)

theorem step_le (x : Bool) (acc n : Nat) (h : acc <= n) : cond x 1 0 + acc <= n + 1 := by
  cases x with
  | true => show 1 + acc <= n + 1; rw [Nat.add_comm]; exact Nat.succ_le_succ h
  | false => show 0 + acc <= n + 1; rw [Nat.zero_add]; exact Nat.le_succ_of_le h

/-- **one count step stays below W.** -/
theorem stc_vb (r : Env G) (x : Bool) (tl : List Bool) (acc : Nat) (hacc : acc <= tl.length)
    (h : 6 * (tl.length + 1) + 2 <= W) (h8 : 8 <= W) :
    VB W (stC (G := G)) (Env.cons (t := .nat) acc (Env.cons (t := .bool) x (Env.cons (t := .list .bool) tl r))) := by
  have cA : (Found.Pnp2965.cV (vcN acc)).length <= W :=
    Nat.le_trans (cvN_le acc (tl.length + 1) (Nat.le_succ_of_le hacc)) h
  refine ⟨?_, ?_, ⟨?_, cA⟩, cA⟩
  · show (Found.Pnp2965.cV (vcN (den (stC (G := G)) (Env.cons (t := .nat) acc (Env.cons (t := .bool) x
      (Env.cons (t := .list .bool) tl r)))))).length <= W
    rw [den_stC]
    exact Nat.le_trans (cvN_le _ _ (step_le x acc tl.length hacc)) h
  · exact Nat.le_trans (cvB_le x) h8
  · exact Nat.le_trans (cvN_le (acc + 1) (tl.length + 1) (Nat.succ_le_succ hacc)) h

/-- **the count term satisfies the value bound.** -/
theorem vb_cnt (l : Tm G (.list .bool)) (r : Env G) (hl : VB W l r) (hs : 6 * (den l r).length + 2 <= W) (h8 : 8 <= W) :
    VB W (cntT l) r := by
  refine ⟨?_, hl, ?_, ?_⟩
  · show (Found.Pnp2965.cV (vcN (den (cntT l) r))).length <= W
    rw [den_cntT]
    exact Nat.le_trans (cvN_le _ _ (cntL_le _)) hs
  · exact Nat.le_trans (cvN_le 0 _ (Nat.zero_le _)) hs
  · refine Found.Pnp3004.rec_inv _ (fun u => 6 * u.length + 2 <= W) ?_ ?_ (den l r) hs
    · intro x tl hq
      have hv : lrec (den (G := G) (Tm.zero) r) (fun a tl acc => den (stC (G := G)) (Env.cons (t := .nat) acc
          (Env.cons (t := .bool) a (Env.cons (t := .list .bool) tl r)))) tl = cntL tl :=
        (lrec_congr (A := Nat) (B := Bool) (0 : Nat) _ (fun b _ acc => cond b 1 0 + acc)
          (fun b tl acc => den_stC r tl b acc) tl).trans (lrec_cnt tl)
      exact stc_vb W r x tl _ (by rw [hv]; exact cntL_le tl) hq h8
    · intro x tl hq
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_succ _)) 2) hq

end Found.Pnp3039

#print axioms Found.Pnp3039.cntL_le
#print axioms Found.Pnp3039.step_le
#print axioms Found.Pnp3039.stc_vb
#print axioms Found.Pnp3039.vb_cnt
