/-
  hodge/TwistBal.lean — T41 cycle 282 (goal G25): balance is invariant under every unit twist, for symbolic m.

  Lean 4 core plus hodge/UnitMul (unit_mul), hodge/APPairIrrGen (range_succ', filter_append', length_map'),
  hodge/Reach49Defs (all_append), hodge/ModHand, lib/NatNorm.
    all_fr_elim / all_fr_intro   (range m).filter p).all g  ⇔  ∀ x < m, p x ⇒ g x
    mul_mod_right                (a·(b mod m)) mod m = (a b) mod m
    tsum_tw                      T_s(t·c) = T_{(st) mod m}(c)
    bal_twist                    bal m c, gcd t m = 1 ⇒ bal m (t·c)
    fam_orbit                    every unit twist of AP(a) + (2q+4a, 4q−8a) (0 < a, 2a < q) is balanced
-/
import hodge.UnitMul
import hodge.APPairIrrGen

namespace TwistBal
open ModHand HalfGeneral Indecomp GcdHand APPair APPairIrrGen UnitMul

theorem all_fr_elim (p g : Nat → Bool) : ∀ m, ((List.range m).filter p).all g = true →
    ∀ x, x < m → p x = true → g x = true
  | 0, _, x, hx, _ => absurd hx (Nat.not_lt_zero x)
  | m + 1, h, x, hx, hp => by
    rw [range_succ', filter_append', Reach49.all_append] at h
    have h1 : ((List.range m).filter p).all g = true := by
      cases a : ((List.range m).filter p).all g with
      | true => rfl
      | false => rw [a] at h; exact Bool.noConfusion h
    cases Nat.lt_or_ge x m with
    | inl l => exact all_fr_elim p g m h1 x l hp
    | inr ge =>
      have ex : x = m := Nat.le_antisymm (Nat.le_of_lt_succ hx) ge
      rw [h1] at h
      rw [ex] at hp ⊢
      have h2 : ([m].filter p).all g = true := h
      have e : [m].filter p = [m] := by
        show (match p m with | true => [m] | false => []) = [m]; rw [hp]
      rw [e] at h2
      have h3 : (g m && true) = true := h2
      cases b : g m with
      | true => rfl
      | false => rw [b] at h3; exact Bool.noConfusion h3

theorem all_fr_intro (p g : Nat → Bool) : ∀ m, (∀ x, x < m → p x = true → g x = true) →
    ((List.range m).filter p).all g = true
  | 0, _ => rfl
  | m + 1, h => by
    rw [range_succ', filter_append', Reach49.all_append,
      all_fr_intro p g m (fun x hx hp => h x (Nat.lt_trans hx (Nat.lt_succ_self m)) hp)]
    show ([m].filter p).all g = true
    cases a : p m with
    | false =>
      have e : [m].filter p = [] := by show (match p m with | true => [m] | false => []) = []; rw [a]
      rw [e]; rfl
    | true =>
      have e : [m].filter p = [m] := by show (match p m with | true => [m] | false => []) = [m]; rw [a]
      rw [e]; show (g m && true) = true; rw [h m (Nat.lt_succ_self m) a]; rfl

theorem mul_mod_right (a b m : Nat) (hm : 0 < m) : (a * (b % m)) % m = (a * b) % m := by
  have ⟨k, hk⟩ := decomp b m hm
  have e : a * b = a * (b % m) + (a * k) * m := by
    conv => lhs; rw [hk]
    exact ((show (a)*((b % m) + (m)*(k)) = (a)*(b % m) + ((a)*(k))*(m) from NatNorm.sound [a, b % m, m, k] (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))) (.add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 3)) (.var 2))) rfl))
  rw [e, add_mul_mod' _ m hm]

def tw (m t : Nat) (c : List Nat) : List Nat := c.map (fun x => (t * x) % m)

theorem tsum_tw (m s t : Nat) (hm : 0 < m) : ∀ c, tsum m s (tw m t c) = tsum m ((s * t) % m) c
  | [] => rfl
  | x :: c => by
    show (s * ((t * x) % m)) % m + tsum m s (tw m t c) = (((s * t) % m) * x) % m + tsum m ((s * t) % m) c
    rw [tsum_tw m s t hm c, mul_mod_right s (t * x) m hm, Nat.mul_comm ((s * t) % m) x, mul_mod_right x (s * t) m hm,
      ((show (s)*((t)*(x)) = (x)*((s)*(t)) from NatNorm.sound [s, t, x] (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.mul (.var 0) (.var 1))) rfl))]

/-- **Balance is invariant under a unit twist.** -/
theorem bal_twist (m t : Nat) (hm : 0 < m) (ht : Nat.gcd t m = 1) (c : List Nat) (hc : bal m c = true) :
    bal m (tw m t c) = true := by
  unfold bal FermatPrime.units at *
  apply all_fr_intro
  intro s hs hp
  have hu : Nat.gcd ((s * t) % m) m = 1 := unit_mul s t m hm (Nat.eq_of_beq_eq_true hp) ht
  have h := all_fr_elim _ _ m hc ((s * t) % m) (Nat.mod_lt _ hm) (by rw [hu]; rfl)
  show Nat.beq (tsum m s (tw m t c) + tsum m s (tw m t c)) ((tw m t c).length * m) = true
  rw [tsum_tw m s t hm c]
  unfold tw; rw [length_map']
  exact h

/-- **Every unit twist of the first pair family is balanced** (0 < a, 2a < q, 8a + b = 4q). -/
theorem fam_orbit (q a b t : Nat) (ha : 0 < a) (h2a : a + a < q) (hb : 8 * a + b = 4 * q)
    (ht : Nat.gcd t (4 * q) = 1) :
    bal (4 * q) (tw (4 * q) t [a, a + q, a + 2 * q, a + 3 * q, 2 * q + 4 * a, b]) = true :=
  bal_twist (4 * q) t (pos4 q (Nat.lt_of_le_of_lt (Nat.zero_le _) h2a)) ht _
    (APPairGen.ap_pair_bal_gen q a b ha h2a hb)

end TwistBal

#print axioms TwistBal.all_fr_elim
#print axioms TwistBal.all_fr_intro
#print axioms TwistBal.mul_mod_right
#print axioms TwistBal.tsum_tw
#print axioms TwistBal.bal_twist
#print axioms TwistBal.fam_orbit
