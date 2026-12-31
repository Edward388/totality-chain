/-
  T330 piece 3640. found/Pnp3640 -- H67 route (i), UConv step u2e-1: the length scan as a fold.
  Folding the counter step stepC (Pnp3637) over a list l from the counter of k gives the counter of k + |l|
  (fold_cnt); every counter up to N has at most lg N + 1 bits (len_le); so along a scan of a list of length at most
  N the fold is GoodF (Pnp3366) with state bound L = lg N + 1 (good_cnt), which is what the scan round roundD_run of
  Pnp3579 needs. Its step bound is then linear in |l| with a factor polynomial in lg N.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3638
import found.Pnp3366

namespace Found.Pnp3640
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp3366 (foldS GoodF)
open Found.Pnp3636 (cnt val_cnt nrm_cnt pow_le_val lg_ge)
open Found.Pnp3637 (stepC stepC_val)

theorem fold_cnt : forall (l : List Bool) (k : Nat), foldS stepC (cnt k) l = cnt (k + l.length)
  | [], _ => rfl
  | b :: l, k => by
    show foldS stepC (stepC (b :: cnt k)) l = cnt (k + (l.length + 1))
    rw [stepC_val]
    show foldS stepC (cnt (k + 1)) l = cnt (k + (l.length + 1))
    rw [fold_cnt l (k + 1), show k + 1 + l.length = k + (l.length + 1) by lib_nat]

theorem len_le (i N : Nat) (h : i <= N) : (cnt i).length <= Found.Pnp2507.lg N + 1 := by
  cases hc : cnt i with
  | nil => exact Nat.zero_le _
  | cons b r =>
    have h1 := pow_le_val b r (by rw [← hc]; exact nrm_cnt i)
    rw [← hc, val_cnt i] at h1
    exact Nat.succ_le_succ (lg_ge r.length N (Nat.le_trans h1 h))

theorem good_cnt (e : PE) (m N : Nat) (hm : forall j, j <= Found.Pnp2507.lg N + 1 -> pe e (j + 1) <= m) :
    forall (l : List Bool) (k : Nat), k + l.length <= N ->
      GoodF (fun _ => True) e stepC m (Found.Pnp2507.lg N + 1) (cnt k) l
  | [], _, _ => True.intro
  | b :: l, k, h => by
    have hk : k <= N := Nat.le_trans (Nat.le_add_right k _) h
    have hk1 : k + 1 <= N := Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le l.length)) k) h
    have hrest : k + 1 + l.length <= N := Nat.le_trans (Nat.le_of_eq (show k + 1 + l.length = k + (l.length + 1) by lib_nat)) h
    refine ⟨True.intro, hm _ (len_le k N hk), len_le k N hk, ?_, ?_⟩
    · rw [stepC_val]
      exact len_le (k + 1) N hk1
    · rw [stepC_val]
      exact good_cnt e m N hm l (k + 1) hrest

end Found.Pnp3640

#print axioms Found.Pnp3640.fold_cnt
#print axioms Found.Pnp3640.len_le
#print axioms Found.Pnp3640.good_cnt
