/-
  lib/ProthTest.lean — T46 shared library, cycle 677 (G516): Pépin/Proth test (sufficiency direction).

    phi_pw     ℤ/M → ℤ/q preserves powers
    sq_gt      2 ≤ x ⇒ ¬ x·x ≤ x
    pepin_test N = 2^{j+1} + 1, a^{2^j} = −1 in ℤ/N ⇒ the only divisors of N are 1, N
    sqN, sq_val, pepin_calc   computational version with core %;  f1 … f4: 5, 17, 257, 65537 are prime (a = 3)
  Lean 4 core only, no axioms.
-/
import lib.LLExample

namespace LibProth
open DetChain LibRing LibMod LibEulerCrit LibLLMod

theorem phi_pw (M' q' : Nat) (hd : ∃ c, M' + 1 = (q' + 1) * c) (x : ZN M') :
    ∀ n, phi M' q' (pw (znR M') x n) = pw (znR q') (phi M' q' x) n
  | 0 => phi_one M' q' hd
  | n + 1 => by
    show phi M' q' ((znR M').mul (pw (znR M') x n) x) = (znR q').mul (pw (znR q') (phi M' q' x) n) (phi M' q' x)
    rw [phi_mul M' q' hd, phi_pw M' q' hd x n]

theorem sq_gt (x : Nat) (h : 2 ≤ x) (h' : x * x ≤ x) : False := by
  obtain ⟨y, rfl⟩ := LibNatSub.le_ex h
  have e : (2 + y) * (2 + y) = (2 + y) * (1 + y) + (2 + y) := by lib_nat
  have h1 : 2 + y ≤ (2 + y) * (1 + y) := by
    have : (2 + y) * (1 + y) = (2 + y) + (2 + y) * y := by lib_nat
    rw [this]; exact Nat.le_add_right _ _
  have h1' : 1 ≤ 2 + y := Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 y)
  have h3 : (2 + y) + 1 ≤ (2 + y) * (2 + y) := by rw [e]; exact Nat.add_le_add h1 h1'
  exact Nat.not_succ_le_self _ (Nat.le_trans h3 h')

theorem pow2_pos : ∀ j, 0 < 2 ^ j
  | 0 => Nat.succ_pos 0
  | j + 1 => by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.lt_of_lt_of_le (pow2_pos j) (Nat.le_add_right _ _)

/-- **Pépin/Proth test.** -/
theorem pepin_test (j N' a : Nat) (hN : N' = 2 ^ (j + 1))
    (h : pw (znR N') (mk N' a) (2 ^ j) = (znR N').neg (znR N').one) : ∀ d, d ∣ N' + 1 → d = 1 ∨ d = N' + 1 := by
  intro d ⟨e, he⟩
  cases Nat.decEq d 1 with
  | isTrue h1 => exact Or.inl h1
  | isFalse hd1 =>
  cases Nat.decEq d (N' + 1) with
  | isTrue h1 => exact Or.inr h1
  | isFalse hdN =>
  exfalso
  obtain ⟨q, f, ⟨hq1, hqp⟩, hqf, hqq⟩ := LibLLMain.small_factor (N' + 1) d e he hd1 hdN (Nat.succ_pos N')
  obtain ⟨b, hb | hb⟩ := LibPow2Ord.parity q
  · apply LibSU2CGSupp.odd_ne_even (2 ^ j) (b * f)
    have : 2 ^ j + 2 ^ j + 1 = N' + 1 := by rw [hN, Nat.pow_succ, Nat.mul_two]
    rw [this, hqf, hb]; lib_nat
  · cases b with
    | zero => rw [hb] at hq1; exact Nat.lt_irrefl 1 hq1
    | succ m =>
      have hqk : q = k m + 1 := by rw [hb]; show m + 1 + (m + 1) + 1 = 2 * (m + 1) + 1; rw [Nat.two_mul]
      subst hqk
      have hd' : ∃ c, N' + 1 = (k m + 1) * c := ⟨f, hqf⟩
      have hx : pw (znR (k m)) (phi N' (k m) (mk N' a)) (2 ^ j) = (znR (k m)).neg (znR (k m)).one := by
        rw [← phi_pw N' (k m) hd', h, phi_neg N' (k m) hd', phi_one N' (k m) hd']
      have hq3 : 2 < k m + 1 := Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le m))))
      have h1lt : 1 < k m + 1 := Nat.lt_trans (Nat.lt_succ_self 1) hq3
      have h2 : (znR (k m)).add (znR (k m)).one (znR (k m)).one ≠ (znR (k m)).zero := by
        intro e2
        have v := congrArg Subtype.val e2
        change md (k m + 1) (md (k m + 1) 1 + md (k m + 1) 1) = md (k m + 1) 0 at v
        rw [md_of_lt (pos (k m)) h1lt, md_of_lt (pos (k m)) hq3, md_of_lt (pos (k m)) (pos (k m))] at v
        exact Nat.noConfusion v
      have hx0 : phi N' (k m) (mk N' a) ≠ (znR (k m)).zero := by
        intro e0
        rw [e0] at hx
        have z : pw (znR (k m)) (znR (k m)).zero (2 ^ j) = (znR (k m)).zero := by
          obtain ⟨t, ht⟩ := LibNatSub.le_ex (pow2_pos j)
          rw [ht, Nat.add_comm]; show (znR (k m)).mul (pw (znR (k m)) (znR (k m)).zero t) (znR (k m)).zero = _; lib_ring
        rw [z] at hx
        have h10 : (znR (k m)).one = (znR (k m)).zero := by
          calc (znR (k m)).one = (znR (k m)).neg ((znR (k m)).neg (znR (k m)).one) := by lib_ring
            _ = (znR (k m)).neg (znR (k m)).zero := by rw [← hx]
            _ = (znR (k m)).zero := by lib_ring
        apply h2; rw [h10]; lib_ring
      have hf := LibFermat.fermat_unit (k m) hqp _ hx0
      obtain ⟨c, hc⟩ := LibPow2Ord.ord2 (znR (k m)) h2 j _ (k m) hx hf
      have hle : 2 ^ (j + 1) ≤ k m := LibLLMain.le_of_wit hc (Nat.lt_trans Nat.zero_lt_one (Nat.lt_of_succ_lt_succ hq3))
      rw [← hN] at hle
      have hge : N' + 1 ≤ k m + 1 := Nat.succ_le_succ hle
      exact sq_gt (N' + 1) (Nat.succ_le_succ (by rw [hN]; exact pow2_pos (j + 1)))
        (Nat.le_trans (Nat.mul_le_mul hge hge) hqq)

/-- a^{2^j} mod (N'+1) by repeated squaring (core %). -/
def sqN (N' a : Nat) : Nat → Nat
  | 0 => ((1 % (N' + 1)) * (a % (N' + 1))) % (N' + 1)
  | j + 1 => (sqN N' a j * sqN N' a j) % (N' + 1)

theorem sq_val (N' a : Nat) : ∀ j, (pw (znR N') (mk N' a) (2 ^ j)).val = sqN N' a j
  | 0 => by
    show md (N' + 1) (md (N' + 1) 1 * md (N' + 1) a) = _
    simp only [← LibNatMod.mod_eq_md (pos N')]; rfl
  | j + 1 => by
    rw [Nat.pow_succ, Nat.mul_two, LibLucasDbl.pw_add']
    show md (N' + 1) ((pw (znR N') (mk N' a) (2 ^ j)).val * (pw (znR N') (mk N' a) (2 ^ j)).val) = _
    rw [sq_val N' a j]
    simp only [← LibNatMod.mod_eq_md (pos N')]; rfl

/-- **Computational version:** if sqN N' a j has the value −1, then N' + 1 is prime. -/
theorem pepin_calc (j N' a : Nat) (hN : N' = 2 ^ (j + 1)) (h : sqN N' a j = (N' * (1 % (N' + 1))) % (N' + 1)) :
    ∀ d, d ∣ N' + 1 → d = 1 ∨ d = N' + 1 :=
  pepin_test j N' a hN (ext N' (by
    rw [sq_val, h]; show _ = md (N' + 1) (N' * md (N' + 1) 1)
    rw [← LibNatMod.mod_eq_md (pos N') 1, ← LibNatMod.mod_eq_md (pos N')]))

theorem f1 : ∀ d, d ∣ 5 → d = 1 ∨ d = 5 := pepin_calc 1 4 3 rfl rfl
theorem f2 : ∀ d, d ∣ 17 → d = 1 ∨ d = 17 := pepin_calc 3 16 3 rfl rfl
theorem f3 : ∀ d, d ∣ 257 → d = 1 ∨ d = 257 := pepin_calc 7 256 3 rfl rfl
theorem f4 : ∀ d, d ∣ 65537 → d = 1 ∨ d = 65537 := pepin_calc 15 65536 3 rfl rfl

end LibProth

#print axioms LibProth.phi_pw
#print axioms LibProth.sq_gt
#print axioms LibProth.pepin_test
#print axioms LibProth.f4

#print axioms LibProth.pow2_pos
#print axioms LibProth.sq_val
#print axioms LibProth.pepin_calc
#print axioms LibProth.f1
#print axioms LibProth.f2
#print axioms LibProth.f3
