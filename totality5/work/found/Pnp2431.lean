/-
  T330 piece 2431. found/Pnp2431 -- the record length bound (cell 3, step (S0')).

  For a verifier within time and witness bound a n^(k+1) + c, the bounded-witness verifier hP (Pnp2430.h_short) runs
  on enc x w (|x| = n, |w| = m <= a n^(k+1) + c) within 10 |enc x w| + 3 + wqB + 1 + (a n^(k+1) + c) steps. rec_bound:
  then 2 m + 2 M + 2 <= KR a c k * (n + 1)^(k+1), with KR a c k = 118 + 40 (a + c) + 24 (k + 1) a + 8 (k + 1)
  (Pnp2427.pow_tight keeps the power cost at degree k + 1). thr: once |z| >= KR * 3^(k+1), with n = |z| + 1,
  KR * (n + 1)^(k+1) <= 1 * |z|^(k+2), so the record fits the witness bound of the universal verifier uR (k + 1).
    * KR, rb_ar, rec_bound, thr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2430
import lib.Semi

namespace Found.Pnp2431

set_option autoImplicit false

open Found.Pnp2391 (powB)
open Found.Pnp2403 (pow_mono_base pow_ge one_mul' mul_pow')
open Found.Pnp2428 (wqB)

def KR (a c k : Nat) : Nat := 118 + 40 * (a + c) + 24 * (k + 1) * a + 8 * (k + 1)

theorem rb_ar (n m B a c Q P A K : Nat) (hn : n <= P) (hm : m <= A * P) (hB : B <= A * P)
    (hac : a + c <= A * P) (hQ : Q <= K * P) (h1 : 1 <= P) :
    54 * n + 32 * m + 6 * B + 2 * (a + c) + 2 * Q + 64 <= (118 + 40 * A + 2 * K) * P := by
  have s := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 54 hn) (Nat.mul_le_mul_left 32 hm)) (Nat.mul_le_mul_left 6 hB)) (Nat.mul_le_mul_left 2 hac))
    (Nat.mul_le_mul_left 2 hQ)) (Nat.mul_le_mul_left 64 h1)
  have e : 54 * P + 32 * (A * P) + 6 * (A * P) + 2 * (A * P) + 2 * (K * P) + 64 * P = (118 + 40 * A + 2 * K) * P := by
    lib_nat
  rw [e] at s
  have e1 : 54 * n + 32 * m + 6 * B + 2 * (a + c) + 2 * Q + 64 = 54 * n + 32 * m + 6 * B + 2 * (a + c) + 2 * Q + 64 * 1 := by
    lib_nat
  rw [e1]
  exact s

theorem rec_bound (a c k n m M : Nat) (hm : m <= a * n ^ (k + 1) + c)
    (hM : M <= 10 * (2 * n + (m + 1 + 1)) + 3 + wqB a (k + 1) c n m + 1 + (a * n ^ (k + 1) + c)) :
    2 * m + 2 * M + 2 <= KR a c k * (n + 1) ^ (k + 1) := by
  have h1 : 1 <= (n + 1) ^ (k + 1) := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) (pow_ge n k)
  have hn : n <= (n + 1) ^ (k + 1) := Nat.le_trans (Nat.le_succ n) (pow_ge n k)
  have hB : a * n ^ (k + 1) + c <= (a + c) * (n + 1) ^ (k + 1) := by
    have s := Nat.add_le_add (Nat.mul_le_mul_left a (pow_mono_base n (n + 1) (Nat.le_succ n) (k + 1)))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one c).symm) (Nat.mul_le_mul_left c h1))
    have e2 : a * (n + 1) ^ (k + 1) + c * (n + 1) ^ (k + 1) = (a + c) * (n + 1) ^ (k + 1) := by lib_nat
    exact Nat.le_trans s (Nat.le_of_eq e2)
  have hac : a + c <= (a + c) * (n + 1) ^ (k + 1) :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ h1)
  have hQ : powB (k + 1) a n <= (12 * (k + 1) * a + 4 * (k + 1)) * (n + 1) ^ (k + 1) := by
    refine Nat.le_trans (Found.Pnp2427.pow_tight n (k + 1) a) ?_
    have s := Nat.mul_le_mul_left (k + 1) (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h1) (12 * a * (n + 1) ^ (k + 1)))
    have e : (k + 1) * (12 * a * (n + 1) ^ (k + 1) + 4 * (n + 1) ^ (k + 1)) =
        (12 * (k + 1) * a + 4 * (k + 1)) * (n + 1) ^ (k + 1) := by lib_nat
    rw [e, Nat.mul_one] at s
    exact s
  have T := rb_ar n m (a * n ^ (k + 1) + c) a c (powB (k + 1) a n) _ (a + c) _ hn (Nat.le_trans hm hB) hB hac hQ h1
  have eK : 118 + 40 * (a + c) + 2 * (12 * (k + 1) * a + 4 * (k + 1)) = KR a c k := by
    show _ = 118 + 40 * (a + c) + 24 * (k + 1) * a + 8 * (k + 1)
    lib_nat
  rw [eK] at T
  refine Nat.le_trans ?_ T
  have s : 2 * m + 2 * M + 2 <= 2 * m + 2 * (10 * (2 * n + (m + 1 + 1)) + 3 + wqB a (k + 1) c n m + 1 +
      (a * n ^ (k + 1) + c)) + 2 := Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hM) _) 2
  refine Nat.le_trans s (Nat.le_of_eq ?_)
  show 2 * m + 2 * (10 * (2 * n + (m + 1 + 1)) + 3 + (4 * n + 2 + (3 * m + 1) + (3 * n + 1) + a + powB (k + 1) a n + c +
    (2 * m + 2 * (a * n ^ (k + 1) + c) + 2) + 1) + 1 + (a * n ^ (k + 1) + c)) + 2 = _
  lib_nat

theorem thr (K k z : Nat) (hz : K * 3 ^ (k + 1) <= z) (h1 : 1 <= z) :
    K * (z + 1 + 1) ^ (k + 1) <= 1 * z ^ (k + 2) := by
  have h3 : z + 1 + 1 <= 3 * z := by
    obtain ⟨d, hd⟩ := Found.Pnp2413.le_split 1 z h1
    subst hd
    exact Nat.le.intro (show d + 1 + 1 + 1 + 2 * d = 3 * (d + 1) by lib_nat)
  have p3 := pow_mono_base _ _ h3 (k + 1)
  rw [mul_pow'] at p3
  have s := Nat.mul_le_mul_left K p3
  rw [Found.Pnp2403.g6] at s
  have s2 := Nat.le_trans s (Nat.mul_le_mul_right (z ^ (k + 1)) hz)
  rw [one_mul']
  show K * (z + 1 + 1) ^ (k + 1) <= z ^ (k + 1) * z
  rw [Nat.mul_comm (z ^ (k + 1)) z]
  exact s2

end Found.Pnp2431

#print axioms Found.Pnp2431.rb_ar
#print axioms Found.Pnp2431.rec_bound
#print axioms Found.Pnp2431.thr
