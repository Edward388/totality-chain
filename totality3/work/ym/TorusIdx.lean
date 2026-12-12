/-
  ym/TorusIdx — T45C-g1 step 40 (periodic box geometry, part 1): the arithmetic behind the link index of
  stmt/clay/WilsonG, linkIdx H (z, μ) = ((((c₀·2H + c₁)·2H + c₂)·2H + c₃)·4 + μ, c_d = z_d + H ∈ [0, 2H)
  (injectivity on the box: ym/TorusSh.linkIdx_injB).
    succ_mul', add_right_cancel', not_lt_self'   by hand (core lemmas of this kind may use propext)
    radix_inj      x·n + r = x'·n + r', r, r' < n ⇒ x = x' ∧ r = r'
    idx_inj        μ.idx = ν.idx ⇒ μ = ν
    site_ext       sites with equal coordinates are equal
  Lean 4 core only, no axioms.
-/
import stmt.clay.WilsonG

namespace TorusIdx

open Open.YangMills Open.YangMillsC

/-- (k + 1) n = k n + n, by hand -/
theorem succ_mul' (k : Nat) : ∀ n, (k + 1) * n = k * n + n
  | 0 => rfl
  | n + 1 => by
    show (k + 1) * n + (k + 1) = k * n + k + (n + 1)
    rw [succ_mul' k n, Nat.add_assoc (k * n) n (k + 1), Nat.add_assoc (k * n) k (n + 1), Nat.add_comm n (k + 1),
      Nat.add_assoc k 1 n, Nat.add_comm 1 n]

/-- a + b = c + b ⇒ a = c, by hand -/
theorem add_right_cancel' {a c : Nat} : ∀ b, a + b = c + b → a = c
  | 0, h => h
  | b + 1, h => add_right_cancel' b (Nat.succ.inj h)

theorem not_lt_self' : ∀ r : Nat, ¬ r < r
  | 0, h => Nat.not_succ_le_zero 0 h
  | r + 1, h => not_lt_self' r (Nat.le_of_succ_le_succ h)

theorem lt_add_mul (n r k : Nat) (hr : r < n) (r' : Nat) : ¬ (r = (k + 1) * n + r') := fun h => by
  have e : (k + 1) * n + r' = n + (k * n + r') := by
    rw [succ_mul', Nat.add_comm (k * n) n, Nat.add_assoc]
  rw [e] at h
  have : n ≤ r := h ▸ Nat.le_add_right n (k * n + r')
  exact not_lt_self' r (Nat.lt_of_lt_of_le hr this)

/-- **mixed-radix uniqueness** -/
theorem radix_inj (n : Nat) {r r' : Nat} (hr : r < n) (hr' : r' < n) : ∀ x x' : Nat,
    x * n + r = x' * n + r' → x = x' ∧ r = r'
  | 0, 0, h => by
    rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add] at h
    exact ⟨rfl, h⟩
  | 0, k + 1, h => by
    rw [Nat.zero_mul, Nat.zero_add] at h
    exact absurd h (lt_add_mul n r k hr r')
  | k + 1, 0, h => by
    rw [Nat.zero_mul, Nat.zero_add] at h
    exact absurd h.symm (lt_add_mul n r' k hr' r)
  | k + 1, k' + 1, h => by
    rw [succ_mul', succ_mul', Nat.add_assoc (k * n) n r, Nat.add_comm n r, ← Nat.add_assoc (k * n) r n,
      Nat.add_assoc (k' * n) n r', Nat.add_comm n r', ← Nat.add_assoc (k' * n) r' n] at h
    have h2 := add_right_cancel' n h
    have ih := radix_inj n hr hr' k k' h2
    exact ⟨congrArg Nat.succ ih.1, ih.2⟩

theorem idx_lt : ∀ μ : Dir, μ.idx < 4
  | .d0 => Nat.le_of_ble_eq_true rfl
  | .d1 => Nat.le_of_ble_eq_true rfl
  | .d2 => Nat.le_of_ble_eq_true rfl
  | .d3 => Nat.le_of_ble_eq_true rfl

theorem idx_inj : ∀ μ ν : Dir, μ.idx = ν.idx → μ = ν
  | .d0, .d0, _ => rfl
  | .d1, .d1, _ => rfl
  | .d2, .d2, _ => rfl
  | .d3, .d3, _ => rfl
  | .d0, .d1, h => Nat.noConfusion h
  | .d0, .d2, h => Nat.noConfusion h
  | .d0, .d3, h => Nat.noConfusion h
  | .d1, .d0, h => Nat.noConfusion h
  | .d1, .d2, h => Nat.noConfusion (Nat.succ.inj h)
  | .d1, .d3, h => Nat.noConfusion (Nat.succ.inj h)
  | .d2, .d0, h => Nat.noConfusion h
  | .d2, .d1, h => Nat.noConfusion (Nat.succ.inj h)
  | .d2, .d3, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
  | .d3, .d0, h => Nat.noConfusion h
  | .d3, .d1, h => Nat.noConfusion (Nat.succ.inj h)
  | .d3, .d2, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))

theorem site_ext : ∀ z z' : Site, z.c0 = z'.c0 → z.c1 = z'.c1 → z.c2 = z'.c2 → z.c3 = z'.c3 → z = z'
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, h0, h1, h2, h3 => by
    cases h0; cases h1; cases h2; cases h3; rfl

end TorusIdx

#print axioms TorusIdx.radix_inj
#print axioms TorusIdx.idx_inj
#print axioms TorusIdx.site_ext
