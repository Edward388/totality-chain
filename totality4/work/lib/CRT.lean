/-
  lib/CRT.lean — T46 shared library, cycle 16: modular inverses and the Chinese remainder theorem.

  Connects LibMod.md (axiom-free remainder) with LibGcd.bezout (integer coefficients).
    inv_mod   coprime m, n, 0 < n  ⇒  ∃ s, md n (m·s) = md n 1          (m is invertible mod n)
    crt       coprime m, n, 0 < m, 0 < n  ⇒  ∀ a b, ∃ x, md m x = md m a ∧ md n x = md n b
  Integers → naturals: the four sign cases of a·m + b·n = 1 become natural-number equations via injectivity of Int.ofNat.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN
import lib.Gcd

namespace LibCRT
open LibMod

theorem ofNat_inj {a b : Nat} (h : Int.ofNat a = Int.ofNat b) : a = b := Int.ofNat.inj h

/-- **Modular inverse.** -/
theorem inv_mod {m n : Nat} (hn : 0 < n) (hc : ∀ d, d ∣ m → d ∣ n → d = 1) : ∃ s, md n (m * s) = md n 1 := by
  obtain ⟨u, v, huv⟩ := LibGcd.coprime_bezout hc
  cases u with
  | ofNat w =>
    refine ⟨w, ?_⟩
    cases v with
    | ofNat v' =>
      -- m w + v' n = 1
      have h : m * w + n * v' = 1 := ofNat_inj (by
        show Int.ofNat m * Int.ofNat w + Int.ofNat n * Int.ofNat v' = 1
        rw [← huv]; lib_int)
      rw [← md_add_mul hn (m * w) v', h]
    | negSucc v'' =>
      -- m w = 1 + n (v''+1)
      have h : m * w = 1 + n * (v'' + 1) := ofNat_inj (by
        show Int.ofNat m * Int.ofNat w = Int.ofNat 1 + Int.ofNat n * (Int.ofNat v'' + 1)
        have e : Int.negSucc v'' = -(Int.ofNat v'' + 1) := rfl
        rw [e] at huv
        calc Int.ofNat m * Int.ofNat w
            = Int.ofNat w * Int.ofNat m + -(Int.ofNat v'' + 1) * Int.ofNat n + Int.ofNat n * (Int.ofNat v'' + 1) := by lib_int
          _ = 1 + Int.ofNat n * (Int.ofNat v'' + 1) := by rw [huv]
          _ = Int.ofNat 1 + Int.ofNat n * (Int.ofNat v'' + 1) := rfl)
      rw [h, md_add_mul hn]
  | negSucc w =>
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ n' =>
      refine ⟨n' * (w + 1), ?_⟩
      have e : Int.negSucc w = -(Int.ofNat w + 1) := rfl
      rw [e] at huv
      cases v with
      | negSucc v'' =>
        have e2 : Int.negSucc v'' = -(Int.ofNat v'' + 1) := rfl
        rw [e2] at huv
        -- 1 + (w+1) m + (v''+1)(n'+1) = 0, contradiction
        have h : 1 + ((w + 1) * m + (v'' + 1) * (n' + 1)) = 0 := ofNat_inj (by
          show Int.ofNat 1 + (Int.ofNat (w + 1) * Int.ofNat m + Int.ofNat (v'' + 1) * Int.ofNat (n' + 1)) = 0
          show (1 : Int) + ((Int.ofNat w + 1) * Int.ofNat m + (Int.ofNat v'' + 1) * (Int.ofNat n' + 1)) = 0
          calc (1 : Int) + ((Int.ofNat w + 1) * Int.ofNat m + (Int.ofNat v'' + 1) * (Int.ofNat n' + 1))
              = 1 + (Int.ofNat w + 1) * Int.ofNat m + (Int.ofNat v'' + 1) * (Int.ofNat n' + 1) := by lib_int
            _ = (-(Int.ofNat w + 1) * Int.ofNat m + -(Int.ofNat v'' + 1) * Int.ofNat (n' + 1))
                + (Int.ofNat w + 1) * Int.ofNat m + (Int.ofNat v'' + 1) * (Int.ofNat n' + 1) := by rw [huv]
            _ = 0 := by show _ = (0 : Int); show (-(Int.ofNat w + 1) * Int.ofNat m + -(Int.ofNat v'' + 1) * (Int.ofNat n' + 1))
                          + (Int.ofNat w + 1) * Int.ofNat m + (Int.ofNat v'' + 1) * (Int.ofNat n' + 1) = 0
                        lib_int)
        rw [show 1 + ((w + 1) * m + (v'' + 1) * (n' + 1)) = ((w + 1) * m + (v'' + 1) * (n' + 1)) + 1 by lib_nat] at h
        exact Nat.noConfusion h
      | ofNat v' =>
        -- v' (n'+1) = 1 + (w+1) m
        have h : v' * (n' + 1) = 1 + (w + 1) * m := ofNat_inj (by
          show Int.ofNat v' * (Int.ofNat n' + 1) = 1 + (Int.ofNat w + 1) * Int.ofNat m
          calc Int.ofNat v' * (Int.ofNat n' + 1)
              = -(Int.ofNat w + 1) * Int.ofNat m + Int.ofNat v' * Int.ofNat (n' + 1) + (Int.ofNat w + 1) * Int.ofNat m := by
                show _ = -(Int.ofNat w + 1) * Int.ofNat m + Int.ofNat v' * (Int.ofNat n' + 1) + (Int.ofNat w + 1) * Int.ofNat m
                lib_int
            _ = 1 + (Int.ofNat w + 1) * Int.ofNat m := by rw [huv])
        -- m s + (n'+1) = 1 + (n'+1)(n' v')
        have h2 : m * (n' * (w + 1)) + (n' + 1) * 1 = 1 + (n' + 1) * (n' * v') := by
          apply LibInt.nadd_right_cancel 0
          calc m * (n' * (w + 1)) + (n' + 1) * 1 + 0 = n' * (1 + (w + 1) * m) + 1 := by lib_nat
            _ = n' * (v' * (n' + 1)) + 1 := by rw [h]
            _ = 1 + (n' + 1) * (n' * v') + 0 := by lib_nat
        rw [← md_add_mul hn (m * (n' * (w + 1))) 1, h2, md_add_mul hn]

/-- **Chinese remainder theorem.** -/
theorem crt {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hc : ∀ d, d ∣ m → d ∣ n → d = 1) (a b : Nat) :
    ∃ x, md m x = md m a ∧ md n x = md n b := by
  obtain ⟨s, hs⟩ := inv_mod hn hc
  obtain ⟨t, ht⟩ := inv_mod hm (fun d d1 d2 => hc d d2 d1)
  refine ⟨a * (n * t) + b * (m * s), ?_, ?_⟩
  · rw [show a * (n * t) + b * (m * s) = a * (n * t) + m * (b * s) by lib_nat, md_add_mul hm,
      ← md_mul_r hm a (n * t), ht, md_mul_r hm, show a * 1 = a by lib_nat]
  · rw [show a * (n * t) + b * (m * s) = b * (m * s) + n * (a * t) by lib_nat, md_add_mul hn,
      ← md_mul_r hn b (m * s), hs, md_mul_r hn, show b * 1 = b by lib_nat]

/-- Test: x ≡ 2 (mod 3), x ≡ 3 (mod 5) has a solution (e.g. 8). -/
example : md 3 8 = 2 ∧ md 5 8 = 3 := ⟨rfl, rfl⟩

end LibCRT

#print axioms LibCRT.inv_mod
#print axioms LibCRT.crt

#print axioms LibCRT.ofNat_inj
