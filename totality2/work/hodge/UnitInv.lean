/-
  hodge/UnitInv.lean — T41 cycle 283 (goal G26): every unit has an inverse mod m (Bezout by hand), axiom-free.

  Lean 4 core plus hodge/TwistBal (mul_mod_right), hodge/APPair (mod_add, decomp), hodge/GcdHand, lib/NatNorm.
  Along core gcd's recursion on ⟨t, m⟩ every entry stays ≡ (multiple of t) mod m: from b = (b mod a) + a k,
  b mod a ≡ (β + k α (m − 1)) t. At the end gcd t m = 1 ≡ γ t.
    cong_add, cong_cancel, bez_go, inverse    gcd t m = 1, m ≥ 2 ⇒ ∃ v, (v t) mod m = 1
-/
import hodge.TwistBal

namespace UnitInv
open ModHand HalfGeneral GcdHand APPair TwistBal

theorem cong_add (x y z m : Nat) (hm : 0 < m) (h : x % m = y % m) : (x + z) % m = (y + z) % m := by
  rw [← mod_add x z m hm, ← mod_add y z m hm, h]

theorem cong_cancel (x y c m' : Nat) (h : (x + c) % (m' + 1) = (y + c) % (m' + 1)) : x % (m' + 1) = y % (m' + 1) := by
  have hm : 0 < m' + 1 := Nat.succ_pos m'
  have h2 := cong_add _ _ (c * m') _ hm h
  rw [((show (x) + (c) + (c)*(m') = (x) + (c)*((m') + 1) from NatNorm.sound [x, c, m'] (.add (.add (.var 0) (.var 1)) (.mul (.var 1) (.var 2))) (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.lit 1)))) rfl)), ((show (y) + (c) + (c)*(m') = (y) + (c)*((m') + 1) from NatNorm.sound [y, c, m'] (.add (.add (.var 0) (.var 1)) (.mul (.var 1) (.var 2))) (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.lit 1)))) rfl)),
    show x + c * (m' + 1) = x + c * (m' + 1) from rfl, add_mul_mod' x (m' + 1) hm c, add_mul_mod' y (m' + 1) hm c] at h2
  exact h2

theorem bez_go (t m' : Nat) : ∀ (f : Nat) (x : (_ : Nat) ×' Nat) (hf : GH x < f),
    (∃ α, (α * t) % (m' + 1) = x.1 % (m' + 1)) → (∃ β, (β * t) % (m' + 1) = x.2 % (m' + 1)) →
    ∃ γ, (γ * t) % (m' + 1) = WellFounded.Nat.fix.go GH GF f x hf % (m' + 1)
  | 0, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, ⟨a, b⟩, hf, ha, hb => by
    show ∃ γ, (γ * t) % (m' + 1) = (if h : a = 0 then b else WellFounded.Nat.fix.go GH GF f ⟨b % a, a⟩ _) % (m' + 1)
    by_cases h0 : a = 0
    · rw [dite_eq_left h0]; exact hb
    · rw [dite_eq_right h0]
      apply bez_go t m' f ⟨b % a, a⟩ _ _ ha
      have ⟨α, hα⟩ := ha
      have ⟨β, hβ⟩ := hb
      have ⟨k, hk⟩ := decomp b a (Nat.pos_of_ne_zero h0)
      have hm : 0 < m' + 1 := Nat.succ_pos m'
      refine ⟨β + k * α * m', ?_⟩
      apply cong_cancel _ _ (k * a) m'
      -- (γ t + k a) ≡ (γ t + k α t) = β t + (k α t) m ≡ β t ≡ b = b mod a + a k
      have e1 : ((β + k * α * m') * t + k * a) % (m' + 1) = ((β + k * α * m') * t + k * (α * t)) % (m' + 1) := by
        rw [Nat.add_comm ((β + k * α * m') * t) (k * a), Nat.add_comm ((β + k * α * m') * t) (k * (α * t))]
        apply cong_add _ _ _ _ hm
        rw [← mul_mod_right k a _ hm, ← hα, mul_mod_right k _ _ hm]
      have e2 : (β + k * α * m') * t + k * (α * t) = β * t + (k * α * t) * (m' + 1) :=
        ((show ((β) + (k)*(α)*(m'))*(t) + (k)*((α)*(t)) = (β)*(t) + ((k)*(α)*(t))*((m') + 1) from NatNorm.sound [β, k, α, m', t] (.add (.mul (.add (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.var 4)) (.mul (.var 1) (.mul (.var 2) (.var 4)))) (.add (.mul (.var 0) (.var 4)) (.mul (.mul (.mul (.var 1) (.var 2)) (.var 4)) (.add (.var 3) (.lit 1)))) rfl))
      rw [e1, e2, add_mul_mod' _ _ hm, hβ]
      show (b % (m' + 1)) = (b % a + k * a) % (m' + 1)
      rw [((show (b % a) + (k)*(a) = (b % a) + (a)*(k) from NatNorm.sound [b % a, k, a] (.add (.var 0) (.mul (.var 1) (.var 2))) (.add (.var 0) (.mul (.var 2) (.var 1))) rfl)), ← hk]

theorem mod_self' (m : Nat) (hm : 0 < m) : m % m = 0 := by
  have := add_mul_mod' 0 m hm 1
  rw [Nat.zero_add, Nat.one_mul, mod_lt' 0 m hm] at this
  exact this

/-- **Inverses mod m.** -/
theorem inverse (t m' : Nat) (hg : Nat.gcd t (m' + 1 + 1) = 1) : ∃ v, (v * t) % (m' + 1 + 1) = 1 := by
  have ⟨γ, hγ⟩ := bez_go t (m' + 1) _ ⟨t, m' + 1 + 1⟩ (eager_gt t) ⟨1, by rw [Nat.one_mul]⟩
    ⟨0, by
      have hm : 0 < m' + 1 + 1 := Nat.succ_pos _
      rw [Nat.zero_mul, mod_lt' 0 _ hm]
      show 0 = (m' + 1 + 1) % (m' + 1 + 1)
      rw [mod_self' _ hm]⟩
  rw [← gcd_go, hg] at hγ
  exact ⟨γ, by rw [hγ]; exact mod_lt' 1 _ (Nat.succ_lt_succ (Nat.succ_pos m'))⟩

end UnitInv

#print axioms UnitInv.cong_add
#print axioms UnitInv.cong_cancel
#print axioms UnitInv.bez_go
#print axioms UnitInv.inverse
