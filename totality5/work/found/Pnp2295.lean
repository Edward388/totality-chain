/-
  T330 piece 2295. found/Pnp2295 -- the two cases of the quasi-polynomial diagonal verifier on standard inputs
  (M5 route (b), step 2: the quasi-polynomial time hierarchy, cases).

  On a verifier input x the cap does not change the certificate test: for m <= |x|, m <= qcap c a k |x| exactly when
  m <= qpC c a k (qcap_iff; when the cap is active both sides hold). With the uncapped bound Kq d = qpC c a |zc d 0| + 1
  of the code d, the capped K of the input enc (zc d n) w is large enough while n < 2^(Kq d) (kxq_small) and equals
  Kq d once 2^(Kq d) <= n (kxq_big, because then the input is longer than the clock). Hence the two cases of Pnp267
  hold for vFq (vFq_sim, vFq_end), with the clocks clk u x of Pnp2294.
    * qcap_iff, len_ge, Kq, kxq_small, kxq_big, vFq_sim, vFq_end.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2294

namespace Found.Pnp2295

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf123 (lgC)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp263 (accF wU)
open Found.Pnp264 (dK dK_a dK_b dK_le pwB pw_small pw_big lt_or_le2)
open Found.Pnp265 (t3 bfV)
open Found.Pnp266 (zc len_zc wR_enc)
open Found.Pnp267 (cX nX yX z0X cX_val nX_val)
open Found.Pnp2292 (qpC)
open Found.Pnp2293 (qcap qcap_eq qcap_le)
open Found.Pnp2294 (bqX KXq clk tXq t0Xq accXq simXq z0Fq DnXq bfXq endXq vFq)

theorem qcap_iff (c a k N m : Nat) (hm : m <= N) : Iff (m <= qcap c a k N) (m <= qpC c a k) := by
  cases lt_or_le2 (N + 1) (pow2 (lgC k ^ c)) with
  | inr h => rw [qcap_eq c a k N h]
  | inl h =>
    have e : qcap c a k N = (a + 1) * (N + 1) := by
      show (a + 1) * dK (N + 1) (lgC k ^ c) = _
      rw [dK_b (N + 1) (lgC k ^ c) (Nat.succ_le_succ (Nat.zero_le N)) (Nat.le_of_lt h)]
    have h1 : m <= qcap c a k N := by
      rw [e]
      exact Nat.le_trans (Nat.le_trans hm (Nat.le_succ N)) (Nat.le_mul_of_pos_left (N + 1) (Nat.succ_pos a))
    have h2 : m <= qpC c a k :=
      Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hm (Nat.le_succ N)) h))
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos a))
    exact Iff.intro (fun _ => h2) (fun _ => h1)

theorem len_ge (d w : List Bool) (n : Nat) : n <= (enc (zc d n) w).length := by
  rw [Found.Owf140.enc_len, len_zc]
  exact Nat.le_trans (Nat.le_add_left n d.length)
    (Nat.le_trans (Nat.le_add_left _ (d.length + 1))
      (Nat.le_trans (Nat.le_add_right _ ((d.length + 1) + (d.length + n)))
        (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ w.length))))

/-- The uncapped K of the code d. -/
def Kq (c a : Nat) (d : List Bool) : Nat := qpC c a (zc d 0).length + 1

theorem z0X_val (d w : List Bool) (n : Nat) : z0X (enc (zc d n) w) = zc d 0 := by
  show zc (cX (enc (zc d n) w)) 0 = zc d 0
  rw [cX_val]

theorem kxq_big (c a : Nat) (d w : List Bool) (n : Nat) (h : pow2 (Kq c a d) <= n) :
    KXq c a (enc (zc d n) w) = Kq c a d := by
  have hl : pow2 (lgC (zc d 0).length ^ c) <= (enc (zc d n) w).length + 1 := by
    have h1 : pow2 (lgC (zc d 0).length ^ c) <= qpC c a (zc d 0).length :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos a)
    have h2 : qpC c a (zc d 0).length < pow2 (Kq c a d) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt (Found.Pnp310.lt_pow2 _))
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_lt h2)
      (Nat.le_trans h (Nat.le_trans (len_ge d w n) (Nat.le_succ _))))
  show qcap c a (z0X (enc (zc d n) w)).length (enc (zc d n) w).length + 1 = _
  rw [z0X_val, qcap_eq c a _ _ hl]
  rfl

theorem kxq_small (c a : Nat) (d w : List Bool) (n : Nat) (h : n < pow2 (Kq c a d)) :
    n < pow2 (KXq c a (enc (zc d n) w)) := by
  cases lt_or_le2 ((enc (zc d n) w).length + 1) (pow2 (lgC (zc d 0).length ^ c)) with
  | inr hl =>
    have e : KXq c a (enc (zc d n) w) = Kq c a d := by
      show qcap c a (z0X (enc (zc d n) w)).length (enc (zc d n) w).length + 1 = _
      rw [z0X_val, qcap_eq c a _ _ hl]
      rfl
    rw [e]
    exact h
  | inl hl =>
    have e : KXq c a (enc (zc d n) w) = (a + 1) * ((enc (zc d n) w).length + 1) + 1 := by
      show qcap c a (z0X (enc (zc d n) w)).length (enc (zc d n) w).length + 1 = _
      rw [z0X_val]
      show (a + 1) * dK ((enc (zc d n) w).length + 1) (lgC (zc d 0).length ^ c) + 1 = _
      rw [dK_b _ _ (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_of_lt hl)]
    rw [e]
    refine Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt (Found.Pnp310.lt_pow2 _))
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans (len_ge d w n) (Nat.le_succ _))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos a)))

section
variable (A : PE) (c a : Nat) (d : List Bool) (n : Nat) (w : List Bool)

theorem vFq_sim (h : n < pow2 (Kq c a d)) :
    vFq A c a (enc (zc d n) w) =
      selE (accF (wU (clk A c a (zc d (n + 1)) (enc (zc d n) w)) d (enc (zc d (n + 1)) w))) [] w.length
        (bqX c a (zc d (n + 1)) (enc (zc d n) w)) := by
  have hp : pwB (nX (enc (zc d n) w)) (KXq c a (enc (zc d n) w)) = tr 1 := by
    rw [nX_val]
    exact pw_small n _ (kxq_small c a d w n h)
  unfold vFq
  rw [hp]
  rw [sel_le _ _ 1 (tr 1).length (Nat.le_refl 1)]
  unfold simXq accXq tXq yX
  rw [cX_val, nX_val, wR_enc]
  rfl

theorem vFq_end (h : pow2 (Kq c a d) <= n) :
    vFq A c a (enc (zc d n) w) =
      selE [] (tr 1) 1 (bfV (t3 (tr (clk A c a (zc d 0) (enc (zc d n) w))) d (zc d 0)) (Kq c a d)
        (pow2 (Kq c a d))).length := by
  have hk := kxq_big c a d w n h
  have hp : pwB (nX (enc (zc d n) w)) (KXq c a (enc (zc d n) w)) = [] := by
    rw [nX_val, hk]
    exact pw_big n _ h
  unfold vFq
  rw [hp]
  rw [sel_gt _ _ 1 ([] : List Bool).length (Nat.lt_succ_self 0)]
  have hD : DnXq c a (enc (zc d n) w) = pow2 (Kq c a d) := by
    show dK (nX (enc (zc d n) w) + 1) (KXq c a (enc (zc d n) w)) = _
    rw [nX_val, hk]
    exact dK_a (n + 1) _ (Nat.le_trans h (Nat.le_succ n))
  unfold endXq bfXq
  rw [hD, hk]
  unfold z0Fq t0Xq
  rw [z0X_val, cX_val]

end

end Found.Pnp2295
#print axioms Found.Pnp2295.qcap_iff
#print axioms Found.Pnp2295.len_ge
#print axioms Found.Pnp2295.Kq
#print axioms Found.Pnp2295.z0X_val
#print axioms Found.Pnp2295.kxq_big
#print axioms Found.Pnp2295.kxq_small
#print axioms Found.Pnp2295.vFq_sim
#print axioms Found.Pnp2295.vFq_end
