/-
  lib/APowCycle.lean — T46 shared library (powers modulo n are periodic; finite tables by kernel computation):
    pow_add_n, pow_mul_n   a^(x+y) = a^x a^y,  a^(p q) = (a^p)^q   (axiom-free)
    pow_one_md             md n (a^p) = 1  ⇒  md n ((a^p)^q) = 1
    pm / pm_spec           a^r % n by repeated multiplication mod n (for large r)
    pow_period             md n (a^p) = 1  ⇒  md n (a^m) = md n (a^(md p m))
    allBelow / allBelow_spec   a Boolean check of f r for every r ≤ N, read back as a statement
    md_eq_mod              md n x = x % n   (so tables are checked with `decide` on %)
    no_small_one           every 0 < r < p has md n (a^r) ≠ 1 (checked)  ⇒  md n (a^m) = 1 → p ∣ m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NatModBridge

namespace LibAPowCycle
open LibMod

theorem pow_add_n (a x : Nat) : ∀ y, a ^ (x + y) = a ^ x * a ^ y
  | 0 => (Nat.mul_one _).symm
  | y + 1 => by
    show a ^ (x + y) * a = a ^ x * (a ^ y * a)
    rw [pow_add_n a x y]; generalize a ^ x = X; generalize a ^ y = Y; lib_nat

theorem pow_mul_n (a p : Nat) : ∀ q, a ^ (p * q) = (a ^ p) ^ q
  | 0 => rfl
  | q + 1 => by
    show a ^ (p * q + p) = (a ^ p) ^ q * a ^ p
    rw [pow_add_n, pow_mul_n a p q]

theorem md_one {n : Nat} (hn : 1 < n) : md n 1 = 1 := md_of_lt (Nat.lt_trans Nat.zero_lt_one hn) hn

theorem pow_one_md {n x : Nat} (hn : 1 < n) (hx : md n x = 1) : ∀ q, md n (x ^ q) = 1
  | 0 => md_one hn
  | q + 1 => by
    show md n (x ^ q * x) = 1
    rw [md_mul (Nat.lt_trans Nat.zero_lt_one hn), pow_one_md hn hx q, hx, Nat.mul_one, md_one hn]

/-- **Periodicity of powers.** -/
theorem pow_period {n a p : Nat} (hn : 1 < n) (hp : md n (a ^ p) = 1) (m : Nat) :
    md n (a ^ m) = md n (a ^ (md p m)) := by
  have hn0 : 0 < n := Nat.lt_trans Nat.zero_lt_one hn
  have e : a ^ m = (a ^ p) ^ (dv p m) * a ^ (md p m) := by
    rw [← pow_mul_n, ← pow_add_n, ← spec p m]
  rw [e, md_mul hn0, pow_one_md hn hp, Nat.one_mul, md_md hn0]

theorem peel_le {r N : Nat} (h : r ≤ N + 1) : r = N + 1 ∨ r ≤ N := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  cases k with
  | zero => exact Or.inl hk
  | succ k => exact Or.inr (Nat.le.intro (k := k) (Nat.succ.inj hk))

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | N + 1 => f (N + 1) && allBelow f N

theorem allBelow_spec (f : Nat → Bool) : ∀ N, allBelow f N = true → ∀ r, r ≤ N → f r = true
  | 0, h, r, hr => by
    cases r with
    | zero => exact h
    | succ r => exact absurd hr (Nat.not_succ_le_zero r)
  | N + 1, h, r, hr => by
    have h' : f (N + 1) = true ∧ allBelow f N = true := by
      change (f (N + 1) && allBelow f N) = true at h
      cases e1 : f (N + 1) with
      | false => rw [e1] at h; exact Bool.noConfusion h
      | true => rw [e1] at h; exact ⟨rfl, h⟩
    cases peel_le hr with
    | inl e => rw [e]; exact h'.1
    | inr hl => exact allBelow_spec f N h'.2 r hl

theorem md_eq_mod {n : Nat} (hn : 0 < n) (x : Nat) : md n x = x % n := (LibNatMod.mod_eq_md hn x).symm

/-- **Order bound from a table**: if no 0 < r < p has a^r ≡ 1, then a^m ≡ 1 forces p ∣ m. -/
theorem no_small_one {n a p : Nat} (hn : 1 < n) (hp0 : 0 < p) (hp : md n (a ^ p) = 1)
    (htab : ∀ r, r < p → 0 < r → md n (a ^ r) ≠ 1) (m : Nat) (hm : md n (a ^ m) = 1) : p ∣ m := by
  rw [pow_period hn hp m] at hm
  cases e : md p m with
  | zero => exact dvd_of_md_zero e
  | succ r =>
    rw [e] at hm
    exact absurd hm (htab (r + 1) (e ▸ md_lt hp0 m) (Nat.succ_pos r))

/-- Powers mod n by repeated multiplication (no large intermediate powers). -/
def pm (a n : Nat) : Nat → Nat
  | 0 => 1 % n
  | r + 1 => (pm a n r * a) % n

theorem pm_spec {n : Nat} (hn : 0 < n) (a : Nat) : ∀ r, a ^ r % n = pm a n r
  | 0 => rfl
  | r + 1 => by
    show (a ^ r * a) % n = (pm a n r * a) % n
    rw [← pm_spec hn a r, ← md_eq_mod hn (a ^ r * a), ← md_eq_mod hn (a ^ r),
      ← md_eq_mod hn (md n (a ^ r) * a), md_mul_l hn]

/-- **Reading a computed table**: the check `allBelow` over r ≤ N gives a^r ≢ 1 (mod n) for 0 < r ≤ N. -/
theorem table_one {n a N : Nat} (hn : 0 < n)
    (h : allBelow (fun r => Nat.beq r 0 || !(Nat.beq (a ^ r % n) 1)) N = true) :
    ∀ r, r < N + 1 → 0 < r → md n (a ^ r) ≠ 1 := by
  intro r hr hr0 he
  have hb := allBelow_spec _ N h r (Nat.le_of_lt_succ hr)
  cases r with
  | zero => exact absurd hr0 (Nat.lt_irrefl 0)
  | succ r =>
    change (!(Nat.beq (a ^ (r + 1) % n) 1)) = true at hb
    rw [md_eq_mod hn] at he
    rw [he] at hb
    exact absurd hb (by decide)

/-- **Order from a table**: a^(N+1) ≡ 1 and the table for r ≤ N ⇒ (a^m ≡ 1 ⇒ (N+1) ∣ m). -/
theorem order_of_table {n a N : Nat} (hn : 1 < n) (hp : a ^ (N + 1) % n = 1)
    (h : allBelow (fun r => Nat.beq r 0 || !(Nat.beq (a ^ r % n) 1)) N = true) (m : Nat)
    (hm : md n (a ^ m) = 1) : (N + 1) ∣ m :=
  no_small_one hn (Nat.succ_pos N) ((md_eq_mod (Nat.lt_trans Nat.zero_lt_one hn) _).trans hp)
    (table_one (Nat.lt_trans Nat.zero_lt_one hn) h) m hm

/-- Example: 3 has order 55 modulo 1331 = 11^3. -/
theorem ord3_1331 (m : Nat) (hm : md 1331 (3 ^ m) = 1) : 55 ∣ m :=
  order_of_table (N := 54) (by decide) (by decide) (by decide) m hm

end LibAPowCycle

#print axioms LibAPowCycle.pow_add_n
#print axioms LibAPowCycle.pow_mul_n
#print axioms LibAPowCycle.pow_one_md
#print axioms LibAPowCycle.pow_period
#print axioms LibAPowCycle.allBelow_spec
#print axioms LibAPowCycle.md_eq_mod
#print axioms LibAPowCycle.no_small_one
#print axioms LibAPowCycle.pm_spec
#print axioms LibAPowCycle.table_one
#print axioms LibAPowCycle.order_of_table
#print axioms LibAPowCycle.ord3_1331

#print axioms LibAPowCycle.md_one
#print axioms LibAPowCycle.peel_le
