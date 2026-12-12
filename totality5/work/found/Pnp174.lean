/-
  T330 piece 174. found/Pnp174 -- the arithmetic of one level (proof complexity ladder, step 3:
  bounded-depth Frege).

  With t = s + 1, K = t + t, P = (m + 1) m, W = (K + 1) 3^K, M = K + K + (m + 1 + m) and
  Z = P (W W) (M M), the counting factor of good_exists is at most (t + t + 1) Z^t
  (fac_le, from len_codeM, len_codeA). With E = 3^K 3^K and m >= t + t + 1 one has
  Z >= (m + 1)(t + t + 1) E (z_ge), hence Z^t >= (m + 1)(t + t + 1) E^t (zpow_ge), and so a
  relevant list of size S < E^t passes the union bound with q = Z Z (level_ok); also
  (m + 1) m <= Z Z (pq_le).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp173

namespace Found.Pnp174

open Found.Pnp99 (mul_assoc')
open Found.Pnp101 (pow_mul')
open Found.Pnp151 (codeM codeA len_codeM len_codeA pow_le_base)
open Found.Pnp155 (pos_pow pow_add')
open Found.Pnp159 (lt_mul_pos)

def Wb (K : Nat) : Nat := (K + 1) * 3 ^ K
def Mof (K m : Nat) : Nat := K + K + (m + 1 + m)
def Zof (t m : Nat) : Nat := ((m + 1) * m) * (Wb (t + t) * Wb (t + t)) * (Mof (t + t) m * Mof (t + t) m)
def Eof (t : Nat) : Nat := 3 ^ (t + t) * 3 ^ (t + t)

theorem one_le_3pow (K : Nat) : 1 <= 3 ^ K := pos_pow 3 (Nat.succ_le_succ (Nat.zero_le 2)) K

theorem wb_ge (K : Nat) : 3 ^ K <= Wb K :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le K)) (Nat.le_refl _))

theorem sq_pow (a t : Nat) : a ^ (t + t) = (a * a) ^ t := (pow_add' a t t).trans (pow_mul' a a t).symm

theorem le_mul_one (a b : Nat) (hb : 1 <= b) : a <= a * b :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one a).symm) (Nat.mul_le_mul_left a hb)

theorem one_le_mul (a b : Nat) (ha : 1 <= a) (hb : 1 <= b) : 1 <= a * b := Nat.mul_le_mul ha hb

theorem mof_pos (K m : Nat) : 1 <= Mof K m :=
  Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_trans (Nat.le_add_right (m + 1) m) (Nat.le_add_left _ (K + K)))

theorem fac_le (t m : Nat) :
    ((m + 1) * m) ^ t * ((codeM (t + t) (t + t)).length * (codeA (Mof (t + t) m) (t + t)).length) <=
      (t + t + 1) * Zof t m ^ t := by
  have hA : (codeA (Mof (t + t) m) (t + t)).length = (Mof (t + t) m * Mof (t + t) m) ^ t := by
    rw [len_codeA]; exact sq_pow _ t
  have hM : (codeM (t + t) (t + t)).length <= (t + t + 1) * (Wb (t + t) * Wb (t + t)) ^ t := by
    have h := len_codeM (t + t) (t + t)
    rw [sq_pow] at h
    exact h
  rw [hA]
  have eZ : Zof t m ^ t = ((m + 1) * m) ^ t * (Wb (t + t) * Wb (t + t)) ^ t * (Mof (t + t) m * Mof (t + t) m) ^ t := by
    show (((m + 1) * m) * (Wb (t + t) * Wb (t + t)) * (Mof (t + t) m * Mof (t + t) m)) ^ t = _
    rw [pow_mul', pow_mul']
  rw [eZ]
  generalize ((m + 1) * m) ^ t = X
  generalize (Wb (t + t) * Wb (t + t)) ^ t = Y at hM
  generalize (Mof (t + t) m * Mof (t + t) m) ^ t = W
  generalize (codeM (t + t) (t + t)).length = cM at hM
  generalize t + t + 1 = c at hM
  refine Nat.le_trans (Nat.mul_le_mul_left X (Nat.mul_le_mul_right W hM)) (Nat.le_of_eq ?_)
  rw [mul_assoc' c Y W, <- mul_assoc' X c (Y * W), Nat.mul_comm X c, mul_assoc' c X (Y * W), <- mul_assoc' X Y W]

theorem z_ge (t m : Nat) (hm : t + t + 1 <= m) : (m + 1) * (t + t + 1) * Eof t <= Zof t m := by
  show (m + 1) * (t + t + 1) * (3 ^ (t + t) * 3 ^ (t + t)) <=
    ((m + 1) * m) * (Wb (t + t) * Wb (t + t)) * (Mof (t + t) m * Mof (t + t) m)
  have hM : 1 <= Mof (t + t) m * Mof (t + t) m := one_le_mul _ _ (mof_pos _ _) (mof_pos _ _)
  refine Nat.le_trans ?_ (le_mul_one _ _ hM)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left (m + 1) hm) (Nat.mul_le_mul (wb_ge _) (wb_ge _))

theorem e_pos (t : Nat) : 1 <= Eof t := one_le_mul _ _ (one_le_3pow _) (one_le_3pow _)

theorem zpow_ge (s m : Nat) (hm : s + 1 + (s + 1) + 1 <= m) :
    (m + 1) * (s + 1 + (s + 1) + 1) * Eof (s + 1) ^ (s + 1) <= Zof (s + 1) m ^ (s + 1) := by
  have hz := z_ge (s + 1) m hm
  have hc : 1 <= (m + 1) * (s + 1 + (s + 1) + 1) := one_le_mul _ _ (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le _))
  have hE : Eof (s + 1) <= Zof (s + 1) m :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hc)) hz
  show (m + 1) * (s + 1 + (s + 1) + 1) * (Eof (s + 1) ^ s * Eof (s + 1)) <= Zof (s + 1) m ^ s * Zof (s + 1) m
  generalize (m + 1) * (s + 1 + (s + 1) + 1) = c at hz hc
  have hp := pow_le_base _ _ hE s
  generalize Eof (s + 1) = E at hz hE hp
  generalize Zof (s + 1) m = Z at hz hE hp
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul hp hz)
  rw [<- mul_assoc' c (E ^ s) E, Nat.mul_comm c (E ^ s), mul_assoc' (E ^ s) c E]

theorem level_ok (s m S : Nat) (hm : s + 1 + (s + 1) + 1 <= m) (hS : S < Eof (s + 1) ^ (s + 1)) :
    S * ((m + 1) * (((m + 1) * m) ^ (s + 1) * ((codeM (s + 1 + (s + 1)) (s + 1 + (s + 1))).length *
      (codeA (s + 1 + (s + 1) + (s + 1 + (s + 1)) + (m + 1 + m)) (s + 1 + (s + 1))).length))) <
      (Zof (s + 1) m * Zof (s + 1) m) ^ (s + 1) := by
  have hf := fac_le (s + 1) m
  have hz := zpow_ge s m hm
  have hzp : 1 <= Zof (s + 1) m ^ (s + 1) :=
    Nat.le_trans (one_le_mul _ _ (one_le_mul _ _ (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le _)))
      (pos_pow _ (e_pos _) _)) hz
  rw [pow_mul' (Zof (s + 1) m) (Zof (s + 1) m) (s + 1)]
  have h1 : S * ((m + 1) * (((m + 1) * m) ^ (s + 1) * ((codeM (s + 1 + (s + 1)) (s + 1 + (s + 1))).length *
      (codeA (s + 1 + (s + 1) + (s + 1 + (s + 1)) + (m + 1 + m)) (s + 1 + (s + 1))).length))) <=
      S * ((m + 1) * ((s + 1 + (s + 1) + 1) * Zof (s + 1) m ^ (s + 1))) :=
    Nat.mul_le_mul_left S (Nat.mul_le_mul_left (m + 1) hf)
  refine Nat.lt_of_le_of_lt h1 ?_
  have hc : 1 <= (m + 1) * (s + 1 + (s + 1) + 1) :=
    one_le_mul _ _ (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le _))
  generalize Zof (s + 1) m ^ (s + 1) = Zt at hz hzp
  generalize Eof (s + 1) ^ (s + 1) = Et at hz hS
  generalize s + 1 + (s + 1) + 1 = c at hz hc
  have e : S * ((m + 1) * (c * Zt)) = (m + 1) * c * S * Zt := by
    rw [<- mul_assoc' (m + 1) c Zt, <- mul_assoc' S ((m + 1) * c) Zt, Nat.mul_comm S ((m + 1) * c)]
  rw [e]
  have h2 : (m + 1) * c * S < Zt := Nat.lt_of_lt_of_le (lt_mul_pos _ _ _ hc hS) hz
  have h3 := lt_mul_pos Zt _ _ hzp h2
  rw [Nat.mul_comm Zt ((m + 1) * c * S)] at h3
  exact h3

theorem pq_le (t m : Nat) : (m + 1) * m <= Zof t m * Zof t m := by
  have hW : 1 <= Wb (t + t) * Wb (t + t) :=
    one_le_mul _ _ (Nat.le_trans (one_le_3pow _) (wb_ge _)) (Nat.le_trans (one_le_3pow _) (wb_ge _))
  have hM : 1 <= Mof (t + t) m * Mof (t + t) m := one_le_mul _ _ (mof_pos _ _) (mof_pos _ _)
  have hZ : (m + 1) * m <= Zof t m := le_mul_one _ _ hM |> Nat.le_trans (le_mul_one _ _ hW)
  cases ez : Zof t m with
  | zero => rw [ez] at hZ; exact Nat.le_trans hZ (Nat.zero_le _)
  | succ z => rw [ez] at hZ; exact Nat.le_trans hZ (le_mul_one _ _ (Nat.succ_le_succ (Nat.zero_le z)))

end Found.Pnp174

#print axioms Found.Pnp174.one_le_3pow
#print axioms Found.Pnp174.wb_ge
#print axioms Found.Pnp174.sq_pow
#print axioms Found.Pnp174.le_mul_one
#print axioms Found.Pnp174.one_le_mul
#print axioms Found.Pnp174.mof_pos
#print axioms Found.Pnp174.fac_le
#print axioms Found.Pnp174.z_ge
#print axioms Found.Pnp174.e_pos
#print axioms Found.Pnp174.zpow_ge
#print axioms Found.Pnp174.level_ok
#print axioms Found.Pnp174.pq_le
