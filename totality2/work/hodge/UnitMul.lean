/-
  hodge/UnitMul.lean — T41 cycle 281 (goal G24): the units of m are closed under multiplication mod m, axiom-free.

  Lean 4 core plus hodge/APPairGen (euclid), hodge/APPair1 (dvd_gcd, dvd_mod), hodge/GcdHand, lib/NatNorm.
    gcd_dvd_go, gcd_dvd   gcd m n divides m and n               (fuel recursion of core gcd)
    one_of_dvd_one        d ∣ 1 ⇒ d = 1
    unit_mul              gcd s m = 1, gcd t m = 1, m > 0 ⇒ gcd ((s t) mod m) m = 1
-/
import hodge.APPairGen

namespace UnitMul
open ModHand HalfGeneral GcdHand APPair APPair1 APPairGen

theorem gcd_dvd_go : ∀ (f : Nat) (x : (_ : Nat) ×' Nat) (hf : GH x < f),
    (∃ i, x.1 = WellFounded.Nat.fix.go GH GF f x hf * i) ∧ (∃ j, x.2 = WellFounded.Nat.fix.go GH GF f x hf * j)
  | 0, _, hf => absurd hf (Nat.not_lt_zero _)
  | f + 1, ⟨m, n⟩, hf => by
    show (∃ i, m = (if h : m = 0 then n else WellFounded.Nat.fix.go GH GF f ⟨n % m, m⟩ _) * i) ∧
      (∃ j, n = (if h : m = 0 then n else WellFounded.Nat.fix.go GH GF f ⟨n % m, m⟩ _) * j)
    by_cases h0 : m = 0
    · rw [dite_eq_left h0, h0]; exact ⟨⟨0, rfl⟩, ⟨1, (Nat.mul_one n).symm⟩⟩
    · rw [dite_eq_right h0]
      have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := gcd_dvd_go f ⟨n % m, m⟩ (Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.pos_of_ne_zero h0))
        (Nat.le_of_lt_succ (show m < f + 1 from hf)))
      refine ⟨⟨j, hj⟩, ?_⟩
      have ⟨k, hk⟩ := decomp n m (Nat.pos_of_ne_zero h0)
      refine ⟨i + j * k, ?_⟩
      calc n = n % m + m * k := hk
        _ = _ := by
          generalize WellFounded.Nat.fix.go GH GF f ⟨n % m, m⟩ _ = g at hi hj ⊢
          show n % m + m * k = g * (i + j * k)
          rw [((show (n % m) + (m)*(k) = (n % m) + (m)*(k) from NatNorm.sound [n % m, m, k] (.add (.var 0) (.mul (.var 1) (.var 2))) (.add (.var 0) (.mul (.var 1) (.var 2))) rfl))]
          have e1 : n % m = g * i := hi
          have e2 : m = g * j := hj
          rw [e1, e2]; exact ((show (g)*(i) + (g)*(j)*(k) = (g)*((i) + (j)*(k)) from NatNorm.sound [g, i, j, k] (.add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 3))) (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))) rfl))

theorem gcd_dvd (m n : Nat) : (∃ i, m = Nat.gcd m n * i) ∧ (∃ j, n = Nat.gcd m n * j) := by
  rw [gcd_go]; exact gcd_dvd_go _ ⟨m, n⟩ _

theorem one_of_dvd_one (d k : Nat) (h : 1 = d * k) : d = 1 := by
  cases d with
  | zero => rw [Nat.zero_mul] at h; exact Nat.noConfusion h
  | succ d =>
    cases d with
    | zero => rfl
    | succ d => exact absurd h (fun h' => APPair1.one_eq_mul (d + 2) k h' (Nat.le_add_left 2 d))

/-- **Units are closed under multiplication.** -/
theorem unit_mul (s t m : Nat) (hm : 0 < m) (hs : Nat.gcd s m = 1) (ht : Nat.gcd t m = 1) :
    Nat.gcd ((s * t) % m) m = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := gcd_dvd ((s * t) % m) m
  generalize Nat.gcd ((s * t) % m) m = g at hi hj ⊢
  -- g ∣ s t  (s t = (s t) mod m + m k)
  have ⟨k, hk⟩ := decomp (s * t) m hm
  have h1 : ∃ a, s * t = g * a := by
    refine ⟨i + j * k, ?_⟩
    have e : s * t % m + m * k = g * i + g * j * k := by rw [hi]; rw [hj]
    rw [hk, e]; exact ((show (g)*(i) + (g)*(j)*(k) = (g)*((i) + (j)*(k)) from NatNorm.sound [g, i, j, k] (.add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 3))) (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))) rfl))
  have h2 : ∃ b, m * t = g * b := ⟨j * t, by rw [hj]; exact ((show (g)*(j)*(t) = (g)*((j)*(t)) from NatNorm.sound [g, j, t] (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))) rfl))⟩
  have ⟨c, hc⟩ := euclid s m g t hs h1 h2
  have ⟨d, hd⟩ := APPair1.dvd_gcd g t m ⟨c, hc⟩ ⟨j, hj⟩
  rw [ht] at hd
  exact one_of_dvd_one g d hd

end UnitMul

#print axioms UnitMul.gcd_dvd
#print axioms UnitMul.one_of_dvd_one
#print axioms UnitMul.unit_mul
