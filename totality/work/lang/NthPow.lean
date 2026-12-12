/-
  lang/NthPow — T49, cycle 581: **n-th power residues mod p for every n | p − 1** (Euler's criterion in general).
  p = J + 2 prime, p − 1 = n·k:
    nth_crit      a ≠ 0:  a is an n-th power  ⇔  a^k = 1
    sym_root      the n-th power residue symbol a^k is an n-th root of unity: (a^k)^n = 1
    sym_mul       (ab)^k = a^k b^k
  (The general statement behind the quadratic, cubic and quartic characters used so far.)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.DLog

namespace NthPow

open FTAChain ZMod OrdMul

variable (J : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)

theorem pos_of_mul (n k : Nat) (h : J + 1 = n * k) : (∃ n', n = n' + 1) ∧ (∃ k', k = k' + 1) := by
  constructor
  · cases n with
    | zero => exact absurd (h.trans (Nat.zero_mul k)) (fun e => Nat.noConfusion e)
    | succ n' => exact ⟨n', rfl⟩
  · cases k with
    | zero => exact absurd (h.trans (Nat.mul_zero n)) (fun e => Nat.noConfusion e)
    | succ k' => exact ⟨k', rfl⟩

include hpr in
/-- **Euler's criterion for n-th powers.** -/
theorem nth_crit (n k : Nat) (hnk : J + 1 = n * k) (a : Zp (J + 1)) (ha : a ≠ (ring (J + 1)).zero) :
    (∃ x, Frobenius.pw (ring (J + 1)) x n = a) ↔ Frobenius.pw (ring (J + 1)) a k = (ring (J + 1)).one := by
  obtain ⟨⟨n', hn'⟩, ⟨k', hk'⟩⟩ := pos_of_mul J n k hnk
  constructor
  · intro ⟨x, hx⟩
    have hx0 : x ≠ (ring (J + 1)).zero := fun e => by
      apply ha; rw [← hx, e, hn']
      show (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) _ n') (ring (J + 1)).zero = _
      exact DetChain.mul_zero _ _
    rw [← hx, TwoPower.pwpow, ← hnk]
    exact unit_pow J hpr x hx0
  · intro hak
    obtain ⟨g, hg⟩ := PrimRoot.primitive_root J hpr
    obtain ⟨s, _, hs⟩ := DLog.mem_pows J g a (J + 1) (DLog.every_unit J hpr g hg a ha)
    have h1 : Frobenius.pw (ring (J + 1)) g (s * k) = (ring (J + 1)).one := by rw [← TwoPower.pwpow, ← hs]; exact hak
    obtain ⟨c, hc⟩ := hg.2 _ h1
    -- s·k = (n·k)·c ⇒ s = n·c
    have hsc : s = n * c := by
      rw [hnk] at hc
      apply Nat.eq_of_mul_eq_mul_left (show 0 < k by rw [hk']; exact Nat.zero_lt_succ _)
      exact (show k * s = s * k by lib_nat).trans (hc.trans (by lib_nat))
    refine ⟨Frobenius.pw (ring (J + 1)) g c, ?_⟩
    rw [TwoPower.pwpow, hs, hsc, Nat.mul_comm]

include hpr in
theorem sym_root (n k : Nat) (hnk : J + 1 = n * k) (a : Zp (J + 1)) (ha : a ≠ (ring (J + 1)).zero) :
    Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) a k) n = (ring (J + 1)).one := by
  rw [TwoPower.pwpow, Nat.mul_comm, ← hnk]; exact unit_pow J hpr a ha

theorem sym_mul (k : Nat) (a b : Zp (J + 1)) :
    Frobenius.pw (ring (J + 1)) ((ring (J + 1)).mul a b) k = (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) a k) (Frobenius.pw (ring (J + 1)) b k) :=
  Frobenius.pw_mul _ a b k

end NthPow

#print axioms NthPow.pos_of_mul
#print axioms NthPow.nth_crit
#print axioms NthPow.sym_root
#print axioms NthPow.sym_mul
