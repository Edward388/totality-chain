/-
  T330 piece 158. found/Pnp158 -- the probability form of the matching switching lemma for
  restrictions extending a base restriction b (proof complexity ladder, step 3: the layer
  induction).

  With l + m = N and msz N b + q = l + 1 (q new pairs at the first step):
  iterX:  for k <= m,  cntRx N b (l + k) * q^k <= cntRx N b l * ((m + 1) m)^k   (ratioX k times);
  tailX:  if (m + 1) m <= q, 1 <= q and t <= k <= m, then
          cntRx N b (l + k) * q^t <= cntRx N b l * ((m + 1) m)^t;
  switch_probX: for budget s = t + t,
      #{rho extending b with l pairs, bad} * q^t
        <= (m + 1) * (cntRx N b l * ((m + 1) m)^t * |codeM w s| * |codeA (2w + 2m + 1) s|).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp157

namespace Found.Pnp158

open Found.Pnp65 (bv)
open Found.Pnp97 (zero_mul')
open Found.Pnp99 (mul_assoc')
open Found.Pnp115 (lsum lsum_const_le)
open Found.Pnp118 (ble_le)
open Found.Pnp124 (allSeq rng mem_rng len_rng lsum_mul_r)
open Found.Pnp133 (Compat)
open Found.Pnp144 (msz)
open Found.Pnp149 (ex_add)
open Found.Pnp151 (codeM codeA pow_le_base)
open Found.Pnp154 (badB)
open Found.Pnp155 (sum_eq cancel pos_pow pow_add' half)
open Found.Pnp156 (inRx cntRx ratioX)
open Found.Pnp157 (switch_countX)

/-- ratioX applied k times. -/
theorem iterX (N l m q : Nat) (b : Nat -> Nat) (hlm : l + m = N) (hq : msz N b + q = l + 1) : forall k, k <= m ->
    cntRx N b (l + k) * q ^ k <= cntRx N b l * ((m + 1) * m) ^ k
  | 0, _ => Nat.le_refl _
  | k + 1, hk => by
    have ih := iterX N l m q b hlm hq k (Nat.le_of_succ_le hk)
    have ⟨M, hM⟩ := ex_add (k + 1) m hk
    have e : (l + k) + (M + 1) = N := by
      rw [<- hlm, hM]
      exact sum_eq l k M
    have hq' : msz N b + (q + k) = l + k + 1 := by
      rw [<- Nat.add_assoc, hq, Nat.add_right_comm l 1 k]
    have h2 := ratioX N (l + k) (M + 1) (q + k) b e hq'
    have mm : M + 1 <= m := by
      rw [hM]
      exact Nat.succ_le_succ (Nat.le_add_right M k)
    have h3 : (M + 1 + 1) * (M + 1) <= (m + 1) * m := Nat.mul_le_mul (Nat.succ_le_succ mm) mm
    have h1 : cntRx N b (l + k + 1) * q <= cntRx N b (l + k + 1) * (q + k) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right q k)
    have h4 : cntRx N b (l + k + 1) * q <= cntRx N b (l + k) * ((m + 1) * m) :=
      Nat.le_trans h1 (Nat.le_trans h2 (Nat.mul_le_mul_left _ h3))
    have e1 : cntRx N b (l + k + 1) * (q ^ k * q) = (cntRx N b (l + k + 1) * q) * q ^ k := by
      rw [Nat.mul_comm (q ^ k) q, mul_assoc']
    have e2 : (cntRx N b (l + k) * ((m + 1) * m)) * q ^ k = (cntRx N b (l + k) * q ^ k) * ((m + 1) * m) :=
      (mul_assoc' _ _ _).trans ((congrArg (fun z => cntRx N b (l + k) * z) (Nat.mul_comm _ _)).trans (mul_assoc' _ _ _).symm)
    have e3 : cntRx N b l * ((m + 1) * m) ^ k * ((m + 1) * m) = cntRx N b l * (((m + 1) * m) ^ k * ((m + 1) * m)) :=
      mul_assoc' _ _ _
    show cntRx N b (l + k + 1) * (q ^ k * q) <= cntRx N b l * (((m + 1) * m) ^ k * ((m + 1) * m))
    exact Nat.le_trans (Nat.le_of_eq e1) (Nat.le_trans (Nat.mul_le_mul_right _ h4) (Nat.le_trans (Nat.le_of_eq e2)
      (Nat.le_trans (Nat.mul_le_mul_right _ ih) (Nat.le_of_eq e3))))

/-- Above the threshold t the counts of extensions decrease geometrically. -/
theorem tailX (N l m q t k : Nat) (b : Nat -> Nat) (hlm : l + m = N) (hq : msz N b + q = l + 1)
    (hD : (m + 1) * m <= q) (hq1 : 1 <= q) (hk : k <= m) (htk : t <= k) :
    cntRx N b (l + k) * q ^ t <= cntRx N b l * ((m + 1) * m) ^ t := by
  have ⟨j, hj⟩ := ex_add t k htk
  have it := iterX N l m q b hlm hq k hk
  have ek : k = t + j := hj.trans (Nat.add_comm j t)
  rw [ek, pow_add', pow_add'] at it
  have e1 : cntRx N b (l + k) * (q ^ t * q ^ j) = (cntRx N b (l + k) * q ^ t) * q ^ j :=
    (mul_assoc' _ _ _).symm
  have h2 : cntRx N b l * (((m + 1) * m) ^ t * ((m + 1) * m) ^ j) <= cntRx N b l * (((m + 1) * m) ^ t * q ^ j) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_le_base _ _ hD j))
  have e3 : cntRx N b l * (((m + 1) * m) ^ t * q ^ j) = (cntRx N b l * ((m + 1) * m) ^ t) * q ^ j :=
    (mul_assoc' _ _ _).symm
  rw [<- ek] at it
  have h := Nat.le_trans (Nat.le_of_eq e1.symm) (Nat.le_trans it (Nat.le_trans h2 (Nat.le_of_eq e3)))
  exact cancel _ _ _ (pos_pow q hq1 j) h

/-- The probability form of the matching switching lemma for extensions of b. -/
theorem switch_probX (N l m w t q : Nat) (b : Nat -> Nat) (hlm : l + m = N) (hq : msz N b + q = l + 1)
    (hD : (m + 1) * m <= q) (hq1 : 1 <= q) (F : List (List (Nat × Nat)))
    (hFt : forall t, t ∈ F -> Compat t t /\ Found.Pnp115.Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w)
    (hFr : forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N) :
    lsum (fun rho => bv (inRx N b l rho && badB N (t + t) F rho)) (allSeq (N + 1) (N + 1)) * q ^ t <=
    (m + 1) * (cntRx N b l * ((m + 1) * m) ^ t *
      ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length)) := by
  have h0 := switch_countX N l m w (t + t) b hlm F hFt hFr
  have e := (lsum_mul_r (fun k => cntRx N b (l + k) * bv (Nat.ble (t + t) (k + k)) *
    ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length)) (q ^ t) (rng (m + 1))).symm
  have hp := lsum_const_le (fun k => cntRx N b (l + k) * bv (Nat.ble (t + t) (k + k)) *
      ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length) * q ^ t)
    (cntRx N b l * ((m + 1) * m) ^ t * ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length))
    (rng (m + 1)) (fun k hk => by
      show cntRx N b (l + k) * bv (Nat.ble (t + t) (k + k)) *
          ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length) * q ^ t <=
        cntRx N b l * ((m + 1) * m) ^ t * ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length)
      cases eb : Nat.ble (t + t) (k + k) with
      | false =>
        have z : cntRx N b (l + k) * bv false = 0 := rfl
        rw [z, zero_mul', zero_mul']
        exact Nat.zero_le _
      | true =>
        have tk := tailX N l m q t k b hlm hq hD hq1 (Nat.le_of_lt_succ (mem_rng _ _ hk)) (half t k (ble_le _ _ eb))
        have o : cntRx N b (l + k) * bv true = cntRx N b (l + k) := Nat.mul_one _
        have e5 : cntRx N b (l + k) * ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length) * q ^ t =
            cntRx N b (l + k) * q ^ t * ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length) :=
          (mul_assoc' _ _ _).trans ((congrArg (fun z => cntRx N b (l + k) * z) (Nat.mul_comm _ _)).trans (mul_assoc' _ _ _).symm)
        rw [o, e5]
        exact Nat.mul_le_mul_right _ tk)
  rw [len_rng] at hp
  exact Nat.le_trans (Nat.mul_le_mul_right _ h0) (Nat.le_trans (Nat.le_of_eq e) hp)

end Found.Pnp158

#print axioms Found.Pnp158.iterX
#print axioms Found.Pnp158.tailX
#print axioms Found.Pnp158.switch_probX
