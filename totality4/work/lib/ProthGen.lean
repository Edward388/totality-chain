/-
  lib/ProthGen.lean — T46 shared library, cycle 678 (G518, G519): general Proth test.

    proth_test  N = c·2^{j+1} + 1, c < 2^{j+1}, a^{c·2^j} = −1 in ℤ/N ⇒ the only divisors of N are 1 and N
    powN, pow_val, proth_calc   computational version with core % (a^c, then j squarings)
    pc, sqc, pc_val, sqc_val, proth_calc  computational version with core %
    p13, p97, p3329, p7681, p40961   13, 97, 3329 = 13·256+1, 7681 = 15·512+1, 40961 = 5·8192+1 are prime
  Lean 4 core only, no axioms.
-/
import lib.ProthTest

namespace LibProthGen
open DetChain LibRing LibMod LibEulerCrit LibLLMod LibProth

/-- (T+1)² ≤ cT + 1 with c < T is a contradiction. -/
theorem bound (T c : Nat) (hc : c < T) (h : (T + 1) * (T + 1) ≤ c * T + 1) : False := by
  have h1 : (c + 1) * T ≤ T * T := Nat.mul_le_mul hc (Nat.le_refl T)
  rw [Nat.succ_mul] at h1
  have e : (T + 1) * (T + 1) = (T * T + 1) + (T + T) := by lib_nat
  rw [e] at h
  have h4 : c * T + 1 + T ≤ T * T + 1 := by
    have : c * T + 1 + T = c * T + T + 1 := by lib_nat
    rw [this]; exact Nat.succ_le_succ h1
  have h5 : (T * T + 1) + (T + T) + T ≤ c * T + 1 + T := Nat.add_le_add_right h T
  have h6 : (T * T + 1) + (T + T + T) ≤ T * T + 1 := by
    have : (T * T + 1) + (T + T + T) = (T * T + 1) + (T + T) + T := by lib_nat
    rw [this]; exact Nat.le_trans h5 h4
  have hT : 1 ≤ T + T + T := Nat.le_trans (Nat.lt_of_le_of_lt (Nat.zero_le c) hc) (Nat.le_add_left T (T + T))
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.add_le_add_left hT _) h6)

/-- **Proth test.** -/
theorem proth_test (j c N' a : Nat) (hN : N' = c * 2 ^ (j + 1)) (hc : c < 2 ^ (j + 1))
    (h : pw (znR N') (mk N' a) (c * 2 ^ j) = (znR N').neg (znR N').one) : ∀ d, d ∣ N' + 1 → d = 1 ∨ d = N' + 1 := by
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
  · apply LibSU2CGSupp.odd_ne_even (c * 2 ^ j) (b * f)
    have : c * 2 ^ j + c * 2 ^ j + 1 = N' + 1 := by rw [hN, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [this, hqf, hb]; lib_nat
  · cases b with
    | zero => rw [hb] at hq1; exact Nat.lt_irrefl 1 hq1
    | succ m =>
      have hqk : q = k m + 1 := by rw [hb]; show m + 1 + (m + 1) + 1 = 2 * (m + 1) + 1; rw [Nat.two_mul]
      subst hqk
      have hd' : ∃ c, N' + 1 = (k m + 1) * c := ⟨f, hqf⟩
      have hx : pw (znR (k m)) (pw (znR (k m)) (phi N' (k m) (mk N' a)) c) (2 ^ j) = (znR (k m)).neg (znR (k m)).one := by
        rw [← LibLucasFrob.pw_mul', ← phi_pw N' (k m) hd', h, phi_neg N' (k m) hd', phi_one N' (k m) hd']
      have hq3 : 2 < k m + 1 := Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le m))))
      have h1lt : 1 < k m + 1 := Nat.lt_trans (Nat.lt_succ_self 1) hq3
      have h2 : (znR (k m)).add (znR (k m)).one (znR (k m)).one ≠ (znR (k m)).zero := by
        intro e2
        have v := congrArg Subtype.val e2
        change md (k m + 1) (md (k m + 1) 1 + md (k m + 1) 1) = md (k m + 1) 0 at v
        rw [md_of_lt (pos (k m)) h1lt, md_of_lt (pos (k m)) hq3, md_of_lt (pos (k m)) (pos (k m))] at v
        exact Nat.noConfusion v
      have hx0 : pw (znR (k m)) (phi N' (k m) (mk N' a)) c ≠ (znR (k m)).zero := by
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
      obtain ⟨c', hc'⟩ := LibPow2Ord.ord2 (znR (k m)) h2 j _ (k m) hx hf
      have hle : 2 ^ (j + 1) ≤ k m := LibLLMain.le_of_wit hc' (Nat.lt_trans Nat.zero_lt_one (Nat.lt_of_succ_lt_succ hq3))
      have hge : 2 ^ (j + 1) + 1 ≤ k m + 1 := Nat.succ_le_succ hle
      apply bound (2 ^ (j + 1)) c hc
      rw [← hN]
      exact Nat.le_trans (Nat.mul_le_mul hge hge) hqq

/-- a^c mod (N'+1) (same form as pw). -/
def pc (N' a : Nat) : Nat → Nat
  | 0 => 1 % (N' + 1)
  | c + 1 => (pc N' a c * (a % (N' + 1))) % (N' + 1)

/-- (a^c)^{2^j} mod (N'+1). -/
def sqc (N' a c : Nat) : Nat → Nat
  | 0 => pc N' a c
  | j + 1 => (sqc N' a c j * sqc N' a c j) % (N' + 1)

theorem pc_val (N' a : Nat) : ∀ c, (pw (znR N') (mk N' a) c).val = pc N' a c
  | 0 => by show md (N' + 1) 1 = _; rw [← LibNatMod.mod_eq_md (pos N')]; rfl
  | c + 1 => by
    show md (N' + 1) ((pw (znR N') (mk N' a) c).val * md (N' + 1) a) = _
    rw [pc_val N' a c, ← LibNatMod.mod_eq_md (pos N'), ← LibNatMod.mod_eq_md (pos N')]; rfl

theorem sqc_val (N' a c : Nat) : ∀ j, (pw (znR N') (mk N' a) (c * 2 ^ j)).val = sqc N' a c j
  | 0 => by rw [Nat.pow_zero, Nat.mul_one]; exact pc_val N' a c
  | j + 1 => by
    rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, LibLucasDbl.pw_add']
    show md (N' + 1) ((pw (znR N') (mk N' a) (c * 2 ^ j)).val * (pw (znR N') (mk N' a) (c * 2 ^ j)).val) = _
    rw [sqc_val N' a c j, ← LibNatMod.mod_eq_md (pos N')]; rfl

/-- **Computational version.** -/
theorem proth_calc (j c N' a : Nat) (hN : N' = c * 2 ^ (j + 1)) (hc : c < 2 ^ (j + 1))
    (h : sqc N' a c j = (N' * (1 % (N' + 1))) % (N' + 1)) : ∀ d, d ∣ N' + 1 → d = 1 ∨ d = N' + 1 :=
  proth_test j c N' a hN hc (ext N' (by
    rw [sqc_val, h]; show _ = md (N' + 1) (N' * md (N' + 1) 1)
    rw [← LibNatMod.mod_eq_md (pos N') 1, ← LibNatMod.mod_eq_md (pos N')]))

theorem p13 : ∀ d, d ∣ 13 → d = 1 ∨ d = 13 := proth_calc 1 3 12 2 rfl (by decide) rfl
theorem p97 : ∀ d, d ∣ 97 → d = 1 ∨ d = 97 := proth_calc 4 3 96 5 rfl (by decide) rfl
theorem p3329 : ∀ d, d ∣ 3329 → d = 1 ∨ d = 3329 := proth_calc 7 13 3328 3 rfl (by decide) rfl
theorem p7681 : ∀ d, d ∣ 7681 → d = 1 ∨ d = 7681 := proth_calc 8 15 7680 13 rfl (by decide) rfl
theorem p40961 : ∀ d, d ∣ 40961 → d = 1 ∨ d = 40961 := proth_calc 12 5 40960 3 rfl (by decide) rfl

end LibProthGen

#print axioms LibProthGen.bound
#print axioms LibProthGen.proth_test
#print axioms LibProthGen.p7681
#print axioms LibProthGen.p40961

#print axioms LibProthGen.pc_val
#print axioms LibProthGen.sqc_val
#print axioms LibProthGen.proth_calc
#print axioms LibProthGen.p13
#print axioms LibProthGen.p97
#print axioms LibProthGen.p3329
