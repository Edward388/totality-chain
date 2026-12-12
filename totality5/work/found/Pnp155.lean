/-
  T330 piece 155. found/Pnp155 -- the probability form of the matching switching lemma
  (proof complexity ladder, step 3: bounded-depth Frege).

  iter: with l + m = N and k <= m,
      cntR N (l + k) * (l + 1)^k <= cntR N l * ((m + 1) m)^k        (ratio applied k times).
  tail: if moreover t <= k and (m + 1) m <= l + 1, then
      cntR N (l + k) * (l + 1)^t <= cntR N l * ((m + 1) m)^t.
  switch_prob: for budget s = t + t,
      #{rho with l pairs, bad} * (l + 1)^t
        <= (m + 1) * (cntR N l * ((m + 1) m)^t * |codeM w s| * |codeA (2w + 2m + 1) s|),
  i.e. the fraction of bad restrictions is at most (m + 1) |Info| ((m + 1) m / (l + 1))^t.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp154

namespace Found.Pnp155

open Found.Pnp65 (bv)
open Found.Pnp97 (zero_mul')
open Found.Pnp99 (mul_assoc')
open Found.Pnp115 (lsum lsum_const_le)
open Found.Pnp118 (ble_le)
open Found.Pnp124 (allSeq rng mem_rng len_rng lsum_mul_r)
open Found.Pnp133 (Compat)
open Found.Pnp144 (inR)
open Found.Pnp145 (cntR ratio)
open Found.Pnp149 (add_cancel_l ex_add)
open Found.Pnp150 (two_succ)
open Found.Pnp151 (codeM codeA pow_le_base)
open Found.Pnp154 (badB switch_count)

theorem sum_eq (l k M : Nat) : (l + k) + (M + 1) = l + (M + (k + 1)) := by
  rw [Nat.add_assoc l k (M + 1), Nat.add_comm k (M + 1), Nat.add_right_comm M 1 k]
  try rfl

/-- The ratio applied k times. -/
theorem iter (N l m : Nat) (hlm : l + m = N) : forall k, k <= m ->
    cntR N (l + k) * (l + 1) ^ k <= cntR N l * ((m + 1) * m) ^ k
  | 0, _ => Nat.le_refl _
  | k + 1, hk => by
    have ih := iter N l m hlm k (Nat.le_of_succ_le hk)
    have ⟨M, hM⟩ := ex_add (k + 1) m hk
    have e : (l + k) + (M + 1) = N := by
      rw [<- hlm, hM]
      exact sum_eq l k M
    have h2 := ratio N (l + k) (M + 1) e
    have mm : M + 1 <= m := by
      rw [hM]
      exact Nat.succ_le_succ (Nat.le_add_right M k)
    have h3 : (M + 1 + 1) * (M + 1) <= (m + 1) * m := Nat.mul_le_mul (Nat.succ_le_succ mm) mm
    have h1 : cntR N (l + k + 1) * (l + 1) <= cntR N (l + k + 1) * (l + k + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_add_right l k))
    have h4 : cntR N (l + k + 1) * (l + 1) <= cntR N (l + k) * ((m + 1) * m) :=
      Nat.le_trans h1 (Nat.le_trans h2 (Nat.mul_le_mul_left _ h3))
    have e1 : cntR N (l + k + 1) * ((l + 1) ^ k * (l + 1)) = (cntR N (l + k + 1) * (l + 1)) * (l + 1) ^ k := by
      rw [Nat.mul_comm ((l + 1) ^ k) (l + 1), mul_assoc']
    have e2 : (cntR N (l + k) * ((m + 1) * m)) * (l + 1) ^ k = (cntR N (l + k) * (l + 1) ^ k) * ((m + 1) * m) := by
      exact (mul_assoc' _ _ _).trans ((congrArg (fun z => cntR N (l + k) * z) (Nat.mul_comm _ _)).trans (mul_assoc' _ _ _).symm)
    have e3 : cntR N l * ((m + 1) * m) ^ k * ((m + 1) * m) = cntR N l * (((m + 1) * m) ^ k * ((m + 1) * m)) :=
      mul_assoc' _ _ _
    show cntR N (l + k + 1) * ((l + 1) ^ k * (l + 1)) <= cntR N l * (((m + 1) * m) ^ k * ((m + 1) * m))
    exact Nat.le_trans (Nat.le_of_eq e1) (Nat.le_trans (Nat.mul_le_mul_right _ h4) (Nat.le_trans (Nat.le_of_eq e2)
      (Nat.le_trans (Nat.mul_le_mul_right _ ih) (Nat.le_of_eq e3))))

theorem cancel (a b c : Nat) (hc : 0 < c) (h : a * c <= b * c) : a <= b := by
  cases Nat.lt_or_ge b a with
  | inr hge => exact hge
  | inl hlt =>
    have h1 : (b + 1) * c <= a * c := Nat.mul_le_mul_right c hlt
    have h2 : b * c + c <= b * c + 0 := Nat.le_trans (Nat.le_of_eq (Nat.succ_mul b c).symm) (Nat.le_trans h1 h)
    exact absurd (add_cancel_l (b * c) c 0 h2) (Nat.not_le_of_gt hc)

theorem pos_pow (a : Nat) (ha : 1 <= a) : forall j, 1 <= a ^ j
  | 0 => Nat.le_refl 1
  | j + 1 => Nat.mul_le_mul (pos_pow a ha j) ha

theorem pow_add' (a t : Nat) : forall j, a ^ (t + j) = a ^ t * a ^ j
  | 0 => (Nat.mul_one _).symm
  | j + 1 => by
    show a ^ (t + j) * a = a ^ t * (a ^ j * a)
    rw [pow_add' a t j, mul_assoc']

/-- Above the threshold t the counts decrease geometrically. -/
theorem tail (N l m t k : Nat) (hlm : l + m = N) (hD : (m + 1) * m <= l + 1) (hk : k <= m) (htk : t <= k) :
    cntR N (l + k) * (l + 1) ^ t <= cntR N l * ((m + 1) * m) ^ t := by
  have ⟨j, hj⟩ := ex_add t k htk
  have it := iter N l m hlm k hk
  have ek : k = t + j := hj.trans (Nat.add_comm j t)
  rw [ek, pow_add', pow_add'] at it
  have e1 : cntR N (l + k) * ((l + 1) ^ t * (l + 1) ^ j) = (cntR N (l + k) * (l + 1) ^ t) * (l + 1) ^ j :=
    (mul_assoc' _ _ _).symm
  have h2 : cntR N l * (((m + 1) * m) ^ t * ((m + 1) * m) ^ j) <= cntR N l * (((m + 1) * m) ^ t * (l + 1) ^ j) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_le_base _ _ hD j))
  have e3 : cntR N l * (((m + 1) * m) ^ t * (l + 1) ^ j) = (cntR N l * ((m + 1) * m) ^ t) * (l + 1) ^ j :=
    (mul_assoc' _ _ _).symm
  rw [<- ek] at it
  have h := Nat.le_trans (Nat.le_of_eq e1.symm) (Nat.le_trans it (Nat.le_trans h2 (Nat.le_of_eq e3)))
  exact cancel _ _ _ (pos_pow (l + 1) (Nat.succ_le_succ (Nat.zero_le l)) j) h

theorem half (t k : Nat) (h : t + t <= k + k) : t <= k := by
  cases Nat.lt_or_ge k t with
  | inr hge => exact hge
  | inl hlt =>
    have h1 : (k + 1) + (k + 1) <= k + k := Nat.le_trans (Nat.add_le_add hlt hlt) h
    rw [<- two_succ k] at h1
    exact absurd (Nat.le_of_succ_le h1) (Nat.not_succ_le_self (k + k))

/-- The probability form of the matching switching lemma. -/
theorem switch_prob (N l m w t : Nat) (hlm : l + m = N) (hD : (m + 1) * m <= l + 1) (F : List (List (Nat × Nat)))
    (hFt : forall t, t ∈ F -> Compat t t /\ Found.Pnp115.Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w)
    (hFr : forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N) :
    lsum (fun rho => bv (inR N l rho && badB N (t + t) F rho)) (allSeq (N + 1) (N + 1)) * (l + 1) ^ t <=
    (m + 1) * (cntR N l * ((m + 1) * m) ^ t *
      ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length)) := by
  have h0 := switch_count N l m w (t + t) hlm F hFt hFr
  have e := (lsum_mul_r (fun k => cntR N (l + k) * bv (Nat.ble (t + t) (k + k)) *
    ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length)) ((l + 1) ^ t) (rng (m + 1))).symm
  have hp := lsum_const_le (fun k => cntR N (l + k) * bv (Nat.ble (t + t) (k + k)) *
      ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length) * (l + 1) ^ t)
    (cntR N l * ((m + 1) * m) ^ t * ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length))
    (rng (m + 1)) (fun k hk => by
      show cntR N (l + k) * bv (Nat.ble (t + t) (k + k)) *
          ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length) * (l + 1) ^ t <=
        cntR N l * ((m + 1) * m) ^ t * ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length)
      cases eb : Nat.ble (t + t) (k + k) with
      | false =>
        have z : cntR N (l + k) * bv false = 0 := rfl
        rw [z, zero_mul', zero_mul']
        exact Nat.zero_le _
      | true =>
        have tk := tail N l m t k hlm hD (Nat.le_of_lt_succ (mem_rng _ _ hk)) (half t k (ble_le _ _ eb))
        have o : cntR N (l + k) * bv true = cntR N (l + k) := Nat.mul_one _
        have e5 : cntR N (l + k) * ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length) * (l + 1) ^ t =
            cntR N (l + k) * (l + 1) ^ t * ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length) :=
          (mul_assoc' _ _ _).trans ((congrArg (fun z => cntR N (l + k) * z) (Nat.mul_comm _ _)).trans (mul_assoc' _ _ _).symm)
        rw [o, e5]
        exact Nat.mul_le_mul_right _ tk)
  rw [len_rng] at hp
  exact Nat.le_trans (Nat.mul_le_mul_right _ h0) (Nat.le_trans (Nat.le_of_eq e) hp)

end Found.Pnp155

#print axioms Found.Pnp155.sum_eq
#print axioms Found.Pnp155.iter
#print axioms Found.Pnp155.cancel
#print axioms Found.Pnp155.pos_pow
#print axioms Found.Pnp155.pow_add'
#print axioms Found.Pnp155.tail
#print axioms Found.Pnp155.half
#print axioms Found.Pnp155.switch_prob
