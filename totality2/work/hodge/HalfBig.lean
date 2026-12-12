/-
  hodge/HalfBig.lean — T41 cycle 1385 (goal G817 — done): in odd degree, a balanced character has exactly half of
  its entries above m/2. For m = 2j + 3 and c balanced with entries in (0, m),
    gcd_two        gcd(2, m) = 1 (2 is a unit)
    dbl_mod        ⟨2a⟩ + m·[2a ≥ m] = 2a for 0 < a < m
    tsum_one       ⟨1·a⟩ summed is Σa for entries in (0, m)
    half_big       2·#{a ∈ c : 2a ≥ m} = |c|,
  comparing the balance equations at the units t = 1 and t = 2. A necessary condition on every Hodge character of
  odd degree (and the count of entries above m/2 is |c|/2, as for complementary pairs).

  Lean 4 core plus hodge/PairsSplit (inR, andL/andR), hodge/FamIndec2 (gcd_one_of), hodge/FamIndec3 (bal_unit),
  hodge/APPairIrrGen (gcd_one), hodge/ModHand, hodge/GcdHand, bsd/TorsionImage (odd_ne_even).
-/
import hodge.PairsSplit
import hodge.FamIndec2
import hodge.FamIndec3
import hodge.APPairIrrGen
import bsd.TorsionImage

namespace HalfBig
open Indecomp PairsSplit

def big (m : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (if Nat.ble m (2 * a) = true then 1 else 0) + big m l

theorem gcd_two (j : Nat) : Nat.gcd 2 (2 * j + 3) = 1 := by
  apply FamIndec2.gcd_one_of
  intro d h2 hm
  cases h2 with
  | intro k hk =>
    match d, k, hk with
    | 0, k, hk => rw [Nat.zero_mul] at hk; exact Nat.noConfusion hk
    | 1, _, _ => rfl
    | 2, _, _ =>
      cases hm with
      | intro q hq =>
        exact absurd (show 2 * (j + 1) + 1 = 2 * q by rw [← hq]; lib_nat) (TorsionImage.odd_ne_even _ _)
    | d + 3, 0, hk => rw [Nat.mul_zero] at hk; exact Nat.noConfusion hk
    | d + 3, k + 1, hk =>
      have e : (d + 3) * (k + 1) = ((d + 3) * k + d) + 1 + 1 + 1 := by lib_nat
      rw [e] at hk
      exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hk))

theorem dbl_mod (m a : Nat) (ha0 : 0 < a) (ham : a < m) :
    (2 * a) % m + m * (if Nat.ble m (2 * a) = true then 1 else 0) = 2 * a := by
  have hm : 0 < m := Nat.lt_trans ha0 ham
  cases h : Nat.ble m (2 * a) with
  | true =>
    have hle : m ≤ 2 * a := Nat.le_of_ble_eq_true h
    have e := GcdHand.sub_add' m (2 * a) hle
    have hs : 2 * a - m < m := by
      have l2 : 2 * a < m + m := by rw [show 2 * a = a + a by lib_nat]; exact Nat.add_lt_add ham ham
      rw [← e] at l2
      exact Nat.lt_of_add_lt_add_right l2
    show (2 * a) % m + m * 1 = 2 * a
    rw [← e, ModHand.add_mod' _ _ hm, ModHand.mod_lt' _ _ hs, Nat.mul_one]
  | false =>
    have hlt : 2 * a < m := by
      cases Nat.lt_or_ge (2 * a) m with
      | inl hl => exact hl
      | inr hg => rw [Nat.ble_eq_true_of_le hg] at h; exact Bool.noConfusion h
    show (2 * a) % m + m * 0 = 2 * a
    rw [ModHand.mod_lt' _ _ hlt, Nat.mul_zero, Nat.add_zero]

theorem sum_rel (m : Nat) : ∀ c : List Nat, c.all (inR m) = true →
    tsum m 2 c + m * big m c = 2 * tsum m 1 c
  | [], _ => rfl
  | a :: l, h => by
    have h' : (inR m a && l.all (inR m)) = true := h
    have ha0 : 0 < a := Nat.le_of_ble_eq_true (andL (andL h'))
    have ham : a < m := Nat.le_of_ble_eq_true (andR (andL h'))
    have ih := sum_rel m l (andR h')
    have dm := dbl_mod m a ha0 ham
    have one : (1 * a) % m = a := by rw [Nat.one_mul]; exact ModHand.mod_lt' _ _ ham
    show (2 * a) % m + tsum m 2 l + m * ((if Nat.ble m (2 * a) = true then 1 else 0) + big m l)
      = 2 * ((1 * a) % m + tsum m 1 l)
    rw [one]
    generalize (if Nat.ble m (2 * a) = true then 1 else 0) = I at dm ⊢
    generalize (2 * a) % m = D at dm ⊢
    rw [show D + tsum m 2 l + m * (I + big m l) = (D + m * I) + (tsum m 2 l + m * big m l) by lib_nat, dm, ih]
    lib_nat

theorem half_big (j : Nat) (c : List Nat) (hr : c.all (inR (2 * j + 3)) = true) (hb : bal (2 * j + 3) c = true) :
    2 * big (2 * j + 3) c = c.length := by
  have h3 : 2 < 2 * j + 3 := Nat.le_add_left 3 (2 * j)
  have u1 := FamIndec3.bal_unit (2 * j + 3) 1 c hb (Nat.lt_trans (Nat.lt_succ_self 1) h3) (APPairIrrGen.gcd_one _)
  have u2 := FamIndec3.bal_unit (2 * j + 3) 2 c hb h3 (gcd_two j)
  have sr := sum_rel (2 * j + 3) c hr
  generalize tsum (2 * j + 3) 1 c = T1 at u1 sr
  generalize tsum (2 * j + 3) 2 c = T2 at u2 sr
  generalize big (2 * j + 3) c = B at sr ⊢
  generalize c.length = L at u1 u2 ⊢
  generalize 2 * j + 3 = m at u1 u2 sr h3 ⊢
  -- (T2 + T2) + 2mB = 4T1 = 2Lm,  T2 + T2 = Lm  ⇒  2mB = Lm
  have e : (T2 + T2) + (2 * B) * m = (T2 + T2) + L * m := by
    calc (T2 + T2) + (2 * B) * m = 2 * (T2 + m * B) := by lib_nat
      _ = 2 * (2 * T1) := by rw [sr]
      _ = (T1 + T1) + (T1 + T1) := by lib_nat
      _ = L * m + L * m := by rw [u1]
      _ = (T2 + T2) + L * m := by rw [u2]
  have e2 := BalAppend.add_cancel _ _ _ e
  exact Nat.eq_of_mul_eq_mul_right (Nat.lt_trans (Nat.zero_lt_succ 1) h3) e2

end HalfBig

#print axioms HalfBig.gcd_two
#print axioms HalfBig.dbl_mod
#print axioms HalfBig.sum_rel
#print axioms HalfBig.half_big
