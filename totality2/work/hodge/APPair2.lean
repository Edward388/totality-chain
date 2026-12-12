/-
  hodge/APPair2.lean — T41 cycle 274 (goal G17): the second pair family. For m = 4q, 2a + c = 2q, 2a + d = 4q, the
  character [a, a+q, a+2q, a+3q, c, d] = AP(a) + (m/2 − 2a, m − 2a) is balanced whenever every unit t has ta ≢ 0 (q);
  for a = 1 this holds for every q ≥ 3 (APPair1.good_unit), so AP(m/4) + (m/2 − 2, m − 2) is balanced for every
  m = 4q ≥ 12.

  Lean 4 core plus hodge/APPair (mod_rep, mod_add, res_ap, ap4, four_form, four_cases, combine), hodge/APPair1, lib/NatNorm.
    mod_two_cases     z < 2m, z mod m = s ⇒ z = s ∨ z = m + s
    pair2_even/odd    ⟨tc⟩ + ⟨td⟩ + 4ρ = 6q   (n₀ even / odd; ⟨2ta⟩ = 2ρ or 2ρ + 2q)
    tsum_key2, ap_pair2_bal, ap_pair2_bal1
-/
import hodge.APPair1

namespace APPair2
open ModHand HalfGeneral Indecomp GcdHand APPair

theorem mod_two_cases (z m s : Nat) (hz : z < m + m) (h : z % m = s) : z = s ∨ z = m + s := by
  cases Nat.lt_or_ge z m with
  | inl l => rw [mod_lt' z m l] at h; exact Or.inl h
  | inr g =>
    have ⟨w, hw⟩ := Nat.le.dest g
    have hwm : w < m := Nat.lt_of_add_lt_add_left (hw ▸ hz)
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le w) hwm
    rw [← hw, Nat.add_comm, add_mod' w m hm, mod_lt' w m hwm] at h
    exact Or.inr (by rw [← hw, h])

theorem res_2q (q t t0 s' g : Nat) (hq : 0 < q) (ht : t = t0 + 4 * s') (hg : t0 = 1 + 2 * g) :
    (t * (2 * q)) % (4 * q) = 2 * q := by
  have h2 : 2 * q < 4 * q := by
    rw [((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le hq (by rw [((show 2*(q) = (q) + (q) from NatNorm.sound [q] (.mul (.lit 2) (.var 0)) (.add (.var 0) (.var 0)) rfl))]; exact Nat.le_add_right q q))
  apply mod_rep _ _ _ (g + 2 * s') h2
  rw [ht, hg]; exact ((show (1 + 2*(g) + 4*(s'))*(2*(q)) = 2*(q) + ((g) + 2*(s'))*(4*(q)) from NatNorm.sound [q, g, s'] (.mul (.add (.add (.lit 1) (.mul (.lit 2) (.var 1))) (.mul (.lit 4) (.var 2))) (.mul (.lit 2) (.var 0))) (.add (.mul (.lit 2) (.var 0)) (.mul (.add (.var 1) (.mul (.lit 2) (.var 2))) (.mul (.lit 4) (.var 0)))) rfl))

theorem res_x2 (q a t ρ N' n0 par h0 : Nat) (hta : t * a = ρ + q * (n0 + 4 * N')) (hn : n0 = par + 2 * h0)
    (hr : 2 * ρ + 2 * q * par < 4 * q) : (t * (2 * a)) % (4 * q) = 2 * ρ + 2 * q * par := by
  apply mod_rep _ _ _ (h0 + 2 * N') hr
  rw [((show (t)*(2*(a)) = 2*((t)*(a)) from NatNorm.sound [t, a] (.mul (.var 0) (.mul (.lit 2) (.var 1))) (.mul (.lit 2) (.mul (.var 0) (.var 1))) rfl)), hta, hn]
  exact ((show 2*((ρ) + (q)*((par) + 2*(h0) + 4*(N'))) = 2*(ρ) + 2*(q)*(par) + ((h0) + 2*(N'))*(4*(q)) from NatNorm.sound [ρ, q, par, h0, N'] (.mul (.lit 2) (.add (.var 0) (.mul (.var 1) (.add (.add (.var 2) (.mul (.lit 2) (.var 3))) (.mul (.lit 4) (.var 4)))))) (.add (.add (.mul (.lit 2) (.var 0)) (.mul (.mul (.lit 2) (.var 1)) (.var 2))) (.mul (.add (.var 3) (.mul (.lit 2) (.var 4))) (.mul (.lit 4) (.var 1)))) rfl))

theorem two_lt (ρ q : Nat) (hρq : ρ < q) : 2 * ρ < 2 * q := by
  rw [((show 2*(ρ) = (ρ) + (ρ) from NatNorm.sound [ρ] (.mul (.lit 2) (.var 0)) (.add (.var 0) (.var 0)) rfl)), ((show 2*(q) = (q) + (q) from NatNorm.sound [q] (.mul (.lit 2) (.var 0)) (.add (.var 0) (.var 0)) rfl))]; exact add_lt_add' _ _ _ _ hρq hρq

theorem pair2_even (q a c d t ρ N' s' t0 g h0 : Nat) (hq : 0 < q) (hρq : ρ < q) (hρ0 : 0 < ρ)
    (hc : 2 * a + c = 2 * q) (hd : 2 * a + d = 4 * q) (ht : t = t0 + 4 * s') (hg : t0 = 1 + 2 * g)
    (hta : t * a = ρ + q * ((0 + 2 * h0) + 4 * N')) :
    (t * c) % (4 * q) + (t * d) % (4 * q) + 4 * ρ = 6 * q := by
  have hm := pos4 q hq
  have h2 := two_lt ρ q hρq
  have hr : 2 * ρ + 2 * q * 0 < 4 * q := by
    rw [((show 2*(ρ) + 2*(q)*0 = 2*(ρ) from NatNorm.sound [ρ, q] (.add (.mul (.lit 2) (.var 0)) (.mul (.mul (.lit 2) (.var 1)) (.lit 0))) (.mul (.lit 2) (.var 0)) rfl))]
    exact Nat.lt_trans h2 (by rw [((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) h2))
  have x2 := res_x2 q a t ρ N' (0 + 2 * h0) 0 h0 hta rfl hr
  rw [((show 2*(ρ) + 2*(q)*0 = 2*(ρ) from NatNorm.sound [ρ, q] (.add (.mul (.lit 2) (.var 0)) (.mul (.mul (.lit 2) (.var 1)) (.lit 0))) (.mul (.lit 2) (.var 0)) rfl))] at x2
  -- d: complement of 2ta
  have hD : (t * d) % (4 * q) + 2 * ρ = 4 * q := by
    apply comp (t * d) (t * (2 * a)) (4 * q) (2 * ρ) hm x2
      (Nat.lt_of_lt_of_le hρ0 (by rw [((show 2*(ρ) = (ρ) + (ρ) from NatNorm.sound [ρ] (.mul (.lit 2) (.var 0)) (.add (.var 0) (.var 0)) rfl))]; exact Nat.le_add_right ρ ρ))
      (Nat.lt_trans h2 (by rw [((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) h2)))
    rw [((show (t)*(d) + (t)*(2*(a)) = (t)*(2*(a) + (d)) from NatNorm.sound [t, a, d] (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.mul (.lit 2) (.var 1)))) (.mul (.var 0) (.add (.mul (.lit 2) (.var 1)) (.var 2))) rfl)), hd]
    exact mod_rep _ 0 _ t hm ((show (t)*(4*(q)) = 0 + (t)*(4*(q)) from NatNorm.sound [t, q] (.mul (.var 0) (.mul (.lit 4) (.var 1))) (.add (.lit 0) (.mul (.var 0) (.mul (.lit 4) (.var 1)))) rfl))
  -- c: ⟨tc⟩ + 2ρ ≡ 2q
  have e := mod_add (t * c) (t * (2 * a)) (4 * q) hm
  rw [x2, ((show (t)*(c) + (t)*(2*(a)) = (t)*(2*(a) + (c)) from NatNorm.sound [t, a, c] (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.mul (.lit 2) (.var 1)))) (.mul (.var 0) (.add (.mul (.lit 2) (.var 1)) (.var 2))) rfl)), hc, res_2q q t t0 s' g hq ht hg] at e
  have hz : (t * c) % (4 * q) + 2 * ρ < 4 * q + 4 * q :=
    add_lt_add' _ _ _ _ (Nat.mod_lt _ hm) (Nat.lt_trans h2 (by rw [((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) h2)))
  have hC : (t * c) % (4 * q) + 2 * ρ = 2 * q := by
    cases mod_two_cases _ _ _ hz e with
    | inl e1 => exact e1
    | inr e2 =>
      have big : (t * c) % (4 * q) + 2 * ρ < 4 * q + 2 * q := add_lt_add' _ _ _ _ (Nat.mod_lt _ hm) h2
      rw [e2] at big; exact absurd big (Nat.lt_irrefl _)
  rw [((show ((t * c) % (4 * q)) + ((t * d) % (4 * q)) + 4*(ρ) = (((t * c) % (4 * q)) + 2*(ρ)) + (((t * d) % (4 * q)) + 2*(ρ)) from NatNorm.sound [(t * c) % (4 * q), (t * d) % (4 * q), ρ] (.add (.add (.var 0) (.var 1)) (.mul (.lit 4) (.var 2))) (.add (.add (.var 0) (.mul (.lit 2) (.var 2))) (.add (.var 1) (.mul (.lit 2) (.var 2)))) rfl)), hC, hD]
  exact ((show 2*(q) + 4*(q) = 6*(q) from NatNorm.sound [q] (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 4) (.var 0))) (.mul (.lit 6) (.var 0)) rfl))

theorem pair2_odd (q a c d t ρ N' s' t0 g h0 : Nat) (hq : 0 < q) (hρq : ρ < q) (hρ0 : 0 < ρ)
    (hc : 2 * a + c = 2 * q) (hd : 2 * a + d = 4 * q) (ht : t = t0 + 4 * s') (hg : t0 = 1 + 2 * g)
    (hta : t * a = ρ + q * ((1 + 2 * h0) + 4 * N')) :
    (t * c) % (4 * q) + (t * d) % (4 * q) + 4 * ρ = 6 * q := by
  have hm := pos4 q hq
  have h2 := two_lt ρ q hρq
  have hr : 2 * ρ + 2 * q * 1 < 4 * q := by
    rw [((show 2*(ρ) + 2*(q)*1 = 2*(ρ) + 2*(q) from NatNorm.sound [ρ, q] (.add (.mul (.lit 2) (.var 0)) (.mul (.mul (.lit 2) (.var 1)) (.lit 1))) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 1))) rfl)), ((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact Nat.add_lt_add_right h2 _
  have x2 := res_x2 q a t ρ N' (1 + 2 * h0) 1 h0 hta rfl hr
  rw [((show 2*(ρ) + 2*(q)*1 = 2*(ρ) + 2*(q) from NatNorm.sound [ρ, q] (.add (.mul (.lit 2) (.var 0)) (.mul (.mul (.lit 2) (.var 1)) (.lit 1))) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 1))) rfl))] at x2
  rw [((show 2*(ρ) + 2*(q)*1 = 2*(ρ) + 2*(q) from NatNorm.sound [ρ, q] (.add (.mul (.lit 2) (.var 0)) (.mul (.mul (.lit 2) (.var 1)) (.lit 1))) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 1))) rfl))] at hr
  have hpos : 0 < 2 * ρ + 2 * q :=
    Nat.lt_of_lt_of_le hρ0 (by rw [((show 2*(ρ) + 2*(q) = (ρ) + ((ρ) + 2*(q)) from NatNorm.sound [ρ, q] (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 1))) (.add (.var 0) (.add (.var 0) (.mul (.lit 2) (.var 1)))) rfl))]; exact Nat.le_add_right ρ _)
  have hD : (t * d) % (4 * q) + (2 * ρ + 2 * q) = 4 * q := by
    apply comp (t * d) (t * (2 * a)) (4 * q) _ hm x2 hpos hr
    rw [((show (t)*(d) + (t)*(2*(a)) = (t)*(2*(a) + (d)) from NatNorm.sound [t, a, d] (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.mul (.lit 2) (.var 1)))) (.mul (.var 0) (.add (.mul (.lit 2) (.var 1)) (.var 2))) rfl)), hd]
    exact mod_rep _ 0 _ t hm ((show (t)*(4*(q)) = 0 + (t)*(4*(q)) from NatNorm.sound [t, q] (.mul (.var 0) (.mul (.lit 4) (.var 1))) (.add (.lit 0) (.mul (.var 0) (.mul (.lit 4) (.var 1)))) rfl))
  have e := mod_add (t * c) (t * (2 * a)) (4 * q) hm
  rw [x2, ((show (t)*(c) + (t)*(2*(a)) = (t)*(2*(a) + (c)) from NatNorm.sound [t, a, c] (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.mul (.lit 2) (.var 1)))) (.mul (.var 0) (.add (.mul (.lit 2) (.var 1)) (.var 2))) rfl)), hc, res_2q q t t0 s' g hq ht hg] at e
  have hz : (t * c) % (4 * q) + (2 * ρ + 2 * q) < 4 * q + 4 * q := add_lt_add' _ _ _ _ (Nat.mod_lt _ hm) hr
  have hC : (t * c) % (4 * q) + (2 * ρ + 2 * q) = 4 * q + 2 * q := by
    cases mod_two_cases _ _ _ hz e with
    | inr e2 => exact e2
    | inl e1 =>
      -- x + 2ρ + 2q = 2q forces 2ρ = 0
      have e3 : (t * c) % (4 * q) + 2 * ρ + 2 * q = 0 + 2 * q := by
        rw [Nat.zero_add, Nat.add_assoc]; exact e1
      have e4 := add_right_cancel' _ _ _ e3
      have : 2 * ρ ≤ 0 := e4 ▸ Nat.le_add_left (2 * ρ) ((t * c) % (4 * q))
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hρ0 (by rw [((show 2*(ρ) = (ρ) + (ρ) from NatNorm.sound [ρ] (.mul (.lit 2) (.var 0)) (.add (.var 0) (.var 0)) rfl))]; exact Nat.le_add_right ρ ρ)) this) (Nat.lt_irrefl 0)
  apply add_right_cancel' _ _ (4 * q)
  rw [((show ((t * c) % (4 * q)) + ((t * d) % (4 * q)) + 4*(ρ) + 4*(q) = (((t * c) % (4 * q)) + (2*(ρ) + 2*(q))) + (((t * d) % (4 * q)) + (2*(ρ) + 2*(q))) from NatNorm.sound [(t * c) % (4 * q), (t * d) % (4 * q), ρ, q] (.add (.add (.add (.var 0) (.var 1)) (.mul (.lit 4) (.var 2))) (.mul (.lit 4) (.var 3))) (.add (.add (.var 0) (.add (.mul (.lit 2) (.var 2)) (.mul (.lit 2) (.var 3)))) (.add (.var 1) (.add (.mul (.lit 2) (.var 2)) (.mul (.lit 2) (.var 3))))) rfl)), hC, hD]
  exact ((show 4*(q) + 2*(q) + 4*(q) = 6*(q) + 4*(q) from NatNorm.sound [q] (.add (.add (.mul (.lit 4) (.var 0)) (.mul (.lit 2) (.var 0))) (.mul (.lit 4) (.var 0))) (.add (.mul (.lit 6) (.var 0)) (.mul (.lit 4) (.var 0))) rfl))

/-- **Key identity, second family.** For odd t with ρ = ⟨ta⟩_q ≠ 0: Σ ⟨t c_i⟩_m = 12q = 3m. -/
theorem tsum_key2 (q a c d t ρ N : Nat) (hq : 0 < q) (hc : 2 * a + c = 2 * q) (hd : 2 * a + d = 4 * q)
    (ht : isOdd t = true) (hN : t * a = ρ + q * N) (hρq : ρ < q) (hρ0 : 0 < ρ) :
    tsum (4 * q) t [a, a + q, a + 2 * q, a + 3 * q, c, d] = 12 * q := by
  show (t * a) % (4 * q) + ((t * (a + q)) % (4 * q) + ((t * (a + 2 * q)) % (4 * q) + ((t * (a + 3 * q)) % (4 * q) + ((t * c) % (4 * q) + ((t * d) % (4 * q) + 0))))) = 12 * q
  rw [((show ((t * a) % (4 * q)) + (((t * (a + q)) % (4 * q)) + (((t * (a + 2 * q)) % (4 * q)) + (((t * (a + 3 * q)) % (4 * q)) + (((t * c) % (4 * q)) + (((t * d) % (4 * q)) + 0))))) = ((t * a) % (4 * q)) + (((t * (a + q)) % (4 * q)) + (((t * (a + 2 * q)) % (4 * q)) + ((t * (a + 3 * q)) % (4 * q)))) + (((t * c) % (4 * q)) + ((t * d) % (4 * q))) from NatNorm.sound [(t * a) % (4 * q), (t * (a + q)) % (4 * q), (t * (a + 2 * q)) % (4 * q), (t * (a + 3 * q)) % (4 * q), (t * c) % (4 * q), (t * d) % (4 * q)] (.add (.var 0) (.add (.var 1) (.add (.var 2) (.add (.var 3) (.add (.var 4) (.add (.var 5) (.lit 0))))))) (.add (.add (.var 0) (.add (.var 1) (.add (.var 2) (.var 3)))) (.add (.var 4) (.var 5))) rfl))]
  have ⟨s', hs⟩ := four_form t ht
  have ⟨N', hN'⟩ := four_cases N
  cases hs with
  | inl hs =>
    cases hN' with
    | inl hn =>
      have hta : t * a = ρ + q * (0 + 4 * N') := by rw [hN, hn]
      exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 1 0 0 1 2 3 0 0 0 0 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
        (pair2_even q a c d t ρ N' s' 1 0 0 hq hρq hρ0 hc hd hs rfl hta)
    | inr hn => cases hn with
      | inl hn =>
        have hta : t * a = ρ + q * (1 + 4 * N') := by rw [hN, hn]
        exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 1 1 1 2 3 0 0 0 0 1 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
          (pair2_odd q a c d t ρ N' s' 1 0 0 hq hρq hρ0 hc hd hs rfl hta)
      | inr hn => cases hn with
        | inl hn =>
          have hta : t * a = ρ + q * (2 + 4 * N') := by rw [hN, hn]
          exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 1 2 2 3 0 1 0 0 1 1 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
            (pair2_even q a c d t ρ N' s' 1 0 1 hq hρq hρ0 hc hd hs rfl hta)
        | inr hn =>
          have hta : t * a = ρ + q * (3 + 4 * N') := by rw [hN, hn]
          exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 1 3 3 0 1 2 0 1 1 1 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
            (pair2_odd q a c d t ρ N' s' 1 0 1 hq hρq hρ0 hc hd hs rfl hta)
  | inr hs =>
    cases hN' with
    | inl hn =>
      have hta : t * a = ρ + q * (0 + 4 * N') := by rw [hN, hn]
      exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 3 0 0 3 2 1 0 0 1 2 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
        (pair2_even q a c d t ρ N' s' 3 1 0 hq hρq hρ0 hc hd hs rfl hta)
    | inr hn => cases hn with
      | inl hn =>
        have hta : t * a = ρ + q * (1 + 4 * N') := by rw [hN, hn]
        exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 3 1 1 0 3 2 0 1 1 2 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
          (pair2_odd q a c d t ρ N' s' 3 1 0 hq hρq hρ0 hc hd hs rfl hta)
      | inr hn => cases hn with
        | inl hn =>
          have hta : t * a = ρ + q * (2 + 4 * N') := by rw [hN, hn]
          exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 3 2 2 1 0 3 0 1 2 2 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
            (pair2_even q a c d t ρ N' s' 3 1 1 hq hρq hρ0 hc hd hs rfl hta)
        | inr hn =>
          have hta : t * a = ρ + q * (3 + 4 * N') := by rw [hN, hn]
          exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 3 3 3 2 1 0 0 1 2 3 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
            (pair2_odd q a c d t ρ N' s' 3 1 1 hq hρq hρ0 hc hd hs rfl hta)

def good2 (q a t : Nat) : Bool := !(Nat.beq ((t * a) % q) 0)

/-- **AP(m/4) + (m/2 − 2a, m − 2a) is balanced** when no unit sends ta to 0 mod q. -/
theorem ap_pair2_bal (q a c d : Nat) (hq : 0 < q) (hc : 2 * a + c = 2 * q) (hd : 2 * a + d = 4 * q)
    (hgood : (FermatPrime.units (4 * q)).all (good2 q a) = true) :
    bal (4 * q) [a, a + q, a + 2 * q, a + 3 * q, c, d] = true := by
  have hodd : (FermatPrime.units (4 * q)).all isOdd = true := by
    rw [((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact GcdHand.units_odd (2 * q)
  unfold bal
  apply all_imp _ _ _ _ (all_and _ _ _ hodd hgood)
  intro t h
  have h' : (isOdd t && good2 q a t) = true := h
  cases ho : isOdd t with
  | false => rw [ho] at h'; exact Bool.noConfusion h'
  | true =>
    rw [ho] at h'
    have hg : (!(Nat.beq ((t * a) % q) 0)) = true := h'
    cases g1 : Nat.beq ((t * a) % q) 0 with
    | true => rw [g1] at hg; exact Bool.noConfusion hg
    | false =>
      have ⟨N, hN⟩ := decomp (t * a) q hq
      have e := tsum_key2 q a c d t _ N hq hc hd ho hN (Nat.mod_lt _ hq) (Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false g1))
      rw [e]
      show Nat.beq (12 * q + 12 * q) (6 * (4 * q)) = true
      rw [((show 6*(4*(q)) = 12*(q) + 12*(q) from NatNorm.sound [q] (.mul (.lit 6) (.mul (.lit 4) (.var 0))) (.add (.mul (.lit 12) (.var 0)) (.mul (.lit 12) (.var 0))) rfl))]
      exact beq_self _

/-- **For every m = 4q ≥ 12, AP(m/4) + (m/2 − 2, m − 2) is balanced.** -/
theorem ap_pair2_bal1 (q c d : Nat) (hq : 3 ≤ q) (hc : 2 + c = 2 * q) (hd : 2 + d = 4 * q) :
    bal (4 * q) [1, 1 + q, 1 + 2 * q, 1 + 3 * q, c, d] = true :=
  ap_pair2_bal q 1 c d (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hq) hc hd
    (filter_all _ _ (fun t hg => by
      have g := APPair1.good_unit q t hq (Nat.eq_of_beq_eq_true hg)
      have g' : (!(Nat.beq ((t * 1) % q) 0) && !(Nat.beq ((t * 1) % q + (t * 1) % q) q)) = true := g
      show (!(Nat.beq ((t * 1) % q) 0)) = true
      cases b1 : Nat.beq ((t * 1) % q) 0 with
      | false => rfl
      | true => rw [b1] at g'; exact Bool.noConfusion g') _)

/-- m = 96: [1, 25, 49, 73, 46, 94]. -/
theorem ap_pair2_96 : bal 96 [1, 25, 49, 73, 46, 94] = true :=
  ap_pair2_bal1 24 46 94 (Nat.le_of_ble_eq_true rfl) rfl rfl

end APPair2

#print axioms APPair2.mod_two_cases
#print axioms APPair2.res_2q
#print axioms APPair2.res_x2
#print axioms APPair2.pair2_even
#print axioms APPair2.pair2_odd
#print axioms APPair2.tsum_key2
#print axioms APPair2.ap_pair2_bal
#print axioms APPair2.ap_pair2_bal1
#print axioms APPair2.ap_pair2_96
