/-
  T330 piece 1276. found/Pnp1276 -- the segregator threshold is below a tower (route (a)-2, step
  (viii), part (b1), PNP_MAP note 91 progress 32: with the tower tw (tw 0 = 1, tw (k+1) = 2^(tw k)),
  X*X <= 2^X for X >= 4 (sq_le), s (X + 1) + w + 1 <= X*X once 2s + w + 1 <= X (lin_sq), so the
  block-count tower of Pnp1232 grows at most two tower levels per step (gT_tw); hence the explicit
  threshold of Pnp1233.ppst_segN is at most tw (3K + 3) with K = 2q(r+1), once q(r+1) >= 4
  (thr_tw)).

  tw; e_sq, e_p2, e_3, sq4, sq_le, lin_sq, tw_lt, tw_mono, tw_le, pw_mono', e_k2, gT_tw, tw_ge, e_thr, le_K,
  e_q, e_10, e_3K, q_le, thr_tw.
    * tw; sq_le, gT_tw, thr_tw.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1233
import lib.Semi

namespace Found.Pnp1276

open Found.Pnp1179 (pw pw_pos pw_mono)
open Found.Pnp1231 (pw_lt pw_base)
open Found.Pnp1232 (gT)

/-- The tower of twos. -/
def tw : Nat -> Nat
  | 0 => 1
  | k + 1 => pw 2 (tw k)

theorem e_sq (X : Nat) : (X + 1) * (X + 1) = X * X + (X + X + 1) := by lib_nat
theorem e_p2 (X : Nat) : pw 2 (X + 1) = pw 2 X + pw 2 X := by
  show 2 * pw 2 X = pw 2 X + pw 2 X
  lib_nat

theorem e_3 (Y : Nat) : Y + Y + 1 <= 3 * Y + 1 := by
  have e : 3 * Y + 1 = Y + Y + 1 + Y := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem sq4 : forall X : Nat, (X + 4) * (X + 4) <= pw 2 (X + 4)
  | 0 => Nat.le_refl 16
  | X + 1 => by
    have ih := sq4 X
    show (X + 4 + 1) * (X + 4 + 1) <= pw 2 (X + 4 + 1)
    rw [e_sq (X + 4), e_p2 (X + 4)]
    refine Nat.add_le_add ih (Nat.le_trans ?_ ih)
    refine Nat.le_trans (e_3 (X + 4)) ?_
    have k : 3 * (X + 4) + 1 <= 4 * (X + 4) := by
      have e : 4 * (X + 4) = 3 * (X + 4) + (X + 4) := by lib_nat
      rw [e]; exact Nat.add_le_add_left (Nat.le_add_left 1 (X + 3)) _
    exact Nat.le_trans k (Nat.mul_le_mul_right _ (Nat.le_add_left 4 X))

theorem sq_le (X : Nat) (h : 4 <= X) : X * X <= pw 2 X := by
  obtain ⟨d, ed⟩ := Found.Pnp1129.le_ex h
  rw [ed, Nat.add_comm 4 d]
  exact sq4 d

theorem lin_sq (s w X : Nat) (h : 2 * s + w + 1 <= X) : s * (X + 1) + w + 1 <= X * X := by
  have h1 : 1 <= X := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) h
  have e : s * (X + 1) + w + 1 = s * X + (s + w + 1) := by lib_nat
  rw [e]
  have k1 : s + w + 1 <= (s + w + 1) * X := Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ h1)
  have k2 : s * X + (s + w + 1) * X = (2 * s + w + 1) * X := by lib_nat
  exact Nat.le_trans (Nat.add_le_add_left k1 _) (Nat.le_trans (Nat.le_of_eq k2) (Nat.mul_le_mul_right X h))

theorem tw_lt (k : Nat) : tw k < tw (k + 1) := pw_lt (tw k)

theorem tw_mono (k : Nat) : forall d, tw k <= tw (k + d)
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (tw_mono k d) (Nat.le_of_lt (tw_lt (k + d)))

theorem tw_le (i j : Nat) (h : i <= j) : tw i <= tw j := by
  obtain ⟨d, ed⟩ := Found.Pnp1129.le_ex h
  rw [ed]; exact tw_mono i d

theorem pw_mono' (a b : Nat) (h : a <= b) : pw 2 a <= pw 2 b := by
  obtain ⟨d, ed⟩ := Found.Pnp1129.le_ex h
  rw [ed]; exact pw_mono 2 (Nat.le_succ 1) a d

theorem e_k2 (k0 j : Nat) : k0 + 2 * (j + 1) = k0 + 2 * j + 1 + 1 := by lib_nat

/-- The block-count tower grows at most two tower levels per step. -/
theorem gT_tw (s w k0 : Nat) (h : 2 * s + w + 1 <= tw (k0 + 1)) (h4 : 4 <= tw (k0 + 1)) :
    forall j, gT s w j <= tw (k0 + 2 * j)
  | 0 => Nat.zero_le _
  | j + 1 => by
    have ih := gT_tw s w k0 h h4 j
    let Y := tw (k0 + 2 * j + 1)
    have hY : tw (k0 + 1) <= Y := tw_le _ _ (Nat.succ_le_succ (Nat.le_add_right k0 _))
    have hp : pw 2 (gT s w j) <= Y := pw_mono' _ _ ih
    show s * (pw 2 (gT s w j) + 1) + w + 1 <= tw (k0 + 2 * (j + 1))
    rw [e_k2]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left s (Nat.succ_le_succ hp)) w) 1) ?_
    refine Nat.le_trans (lin_sq s w Y (Nat.le_trans h hY)) ?_
    exact sq_le Y (Nat.le_trans h4 hY)

theorem tw_ge : forall k, k + 1 <= tw k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.le_trans (Nat.succ_le_succ (tw_ge k)) (pw_lt (tw k))

theorem e_thr (q R : Nat) : 2 * (8 * q * R + 1) + q + 1 <= 9 * (2 * q * R) + 3 + q := by
  have e : 2 * (8 * q * R + 1) + q + 1 + 2 * q * R = 9 * (2 * q * R) + 3 + q := by lib_nat
  rw [<- e]; exact Nat.le_add_right _ _

theorem le_K (K : Nat) (h : 8 <= K) : 10 * K + 3 <= 2 * (K * K) := by
  have k1 : 8 * K <= K * K := Nat.mul_le_mul_right K h
  have h1 : 3 <= 6 * K := Nat.le_trans (Nat.le_trans (Nat.le_add_right 3 45) (Nat.le_refl 48)) (Nat.mul_le_mul_left 6 h)
  have e : 2 * (8 * K) = 10 * K + 6 * K := by lib_nat
  exact Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_trans (Nat.le_of_eq e.symm) (Nat.mul_le_mul_left 2 k1))

theorem e_q (q R : Nat) : 2 * q * R = q * R + q * R := by lib_nat

theorem e_10 (K q : Nat) (h : q <= K) : 9 * K + 3 + q <= 10 * K + 3 := by
  have e : 10 * K + 3 = 9 * K + 3 + K := by lib_nat
  rw [e]; exact Nat.add_le_add_left h _

theorem e_3K (K : Nat) : K + 2 * (K + 1) = 3 * K + 2 := by lib_nat

theorem q_le (q R : Nat) (hR : 1 <= R) : q <= 2 * q * R := by
  have k : q <= q * R := Nat.le_trans (Nat.le_of_eq (Nat.mul_one q).symm) (Nat.mul_le_mul_left q hR)
  rw [e_q]; exact Nat.le_trans k (Nat.le_add_right _ _)

/-- The explicit segregator threshold is below a tower of height 3K + 3, K = 2q(r+1) >= 8. -/
theorem thr_tw (q r : Nat) (hK : 8 <= 2 * q * (r + 1)) :
    pw 2 (gT (8 * q * (r + 1) + 1) q (2 * q * (r + 1) + 1)) <= tw (3 * (2 * q * (r + 1)) + 3) := by
  have hq : q <= 2 * q * (r + 1) := q_le q (r + 1) (Nat.succ_le_succ (Nat.zero_le r))
  have h4K : 4 <= 2 * q * (r + 1) := Nat.le_trans (Nat.le_add_right 4 4) hK
  have hp : 2 * ((2 * q * (r + 1)) * (2 * q * (r + 1))) <= tw (2 * q * (r + 1) + 1) :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (sq_le _ h4K))
      (pw_mono' (2 * q * (r + 1) + 1) (tw (2 * q * (r + 1))) (tw_ge _))
  have h1 : 2 * (8 * q * (r + 1) + 1) + q + 1 <= tw (2 * q * (r + 1) + 1) :=
    Nat.le_trans (e_thr q (r + 1)) (Nat.le_trans (e_10 _ q hq) (Nat.le_trans (le_K _ hK) hp))
  have h4 : 4 <= tw (2 * q * (r + 1) + 1) :=
    Nat.le_trans (Nat.le_add_right 4 4) (Nat.le_trans hK (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) (tw_ge (2 * q * (r + 1) + 1)))))
  have g := gT_tw (8 * q * (r + 1) + 1) q (2 * q * (r + 1)) h1 h4 (2 * q * (r + 1) + 1)
  rw [e_3K] at g
  exact pw_mono' _ _ g

end Found.Pnp1276

#print axioms Found.Pnp1276.e_sq
#print axioms Found.Pnp1276.e_p2
#print axioms Found.Pnp1276.e_3
#print axioms Found.Pnp1276.sq4
#print axioms Found.Pnp1276.sq_le
#print axioms Found.Pnp1276.lin_sq
#print axioms Found.Pnp1276.tw_lt
#print axioms Found.Pnp1276.tw_mono
#print axioms Found.Pnp1276.tw_le
#print axioms Found.Pnp1276.pw_mono'
#print axioms Found.Pnp1276.e_k2
#print axioms Found.Pnp1276.gT_tw
#print axioms Found.Pnp1276.tw_ge
#print axioms Found.Pnp1276.e_thr
#print axioms Found.Pnp1276.le_K
#print axioms Found.Pnp1276.e_q
#print axioms Found.Pnp1276.e_10
#print axioms Found.Pnp1276.q_le
#print axioms Found.Pnp1276.e_3K
#print axioms Found.Pnp1276.thr_tw
