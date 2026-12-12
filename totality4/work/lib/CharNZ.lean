/-
  lib/CharNZ.lean — T46 shared library (G1597c): in a ring with 1 ≠ 0 and characteristic p (prime), k ≠ 0 for 1 ≤ k < p.

    coprime_lt     1 ≤ k ≤ p − 1 ⇒ gcd(k, p) = 1 (every common divisor is 1)
    castN_ne       castN k ≠ 0 for 1 ≤ k ≤ p − 1     (Bézout a·k + b·p = 1, pushed into the ring by castZ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CastZ
import lib.Gcd
import lib.ZpField

namespace LibCharNZ
open DetChain LibRing

theorem coprime_lt (p1 : Nat) (hp : LibZp.Prime1 p1) (k : Nat) (h1 : 1 ≤ k) (hk : k ≤ p1) :
    ∀ d, d ∣ k → d ∣ p1 + 1 → d = 1 := fun d hdk hdp =>
  match hp d hdp with
  | Or.inl h => h
  | Or.inr h => by
    obtain ⟨c, hc⟩ := hdk
    rw [h] at hc
    cases c with
    | zero => rw [hc] at h1; exact absurd h1 (Nat.not_succ_le_zero 0)
    | succ c =>
      have : p1 + 1 ≤ k := by
        rw [hc, show (p1 + 1) * (c + 1) = (p1 + 1) + (p1 + 1) * c by lib_nat]; exact Nat.le_add_right _ _
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hk) this) (Nat.lt_irrefl _)

variable {R : Type} (K : CRing R)

/-- **Small integers are nonzero in characteristic p.** -/
theorem castN_ne (p1 : Nat) (hp : LibZp.Prime1 p1) (hch : castN K (p1 + 1) = K.zero) (h10 : K.one ≠ K.zero)
    (k : Nat) (h1 : 1 ≤ k) (hk : k ≤ p1) : castN K k ≠ K.zero := fun h0 => by
  obtain ⟨a, b, hab⟩ := LibGcd.coprime_bezout (coprime_lt p1 hp k h1 hk)
  have e := congrArg (castZ K) hab
  rw [LibCastZ.castZ_add, LibCastZ.castZ_mul, LibCastZ.castZ_mul] at e
  have e1 : castZ K (Int.ofNat k) = castN K k := rfl
  have e2 : castZ K (Int.ofNat (p1 + 1)) = castN K (p1 + 1) := rfl
  have e3 : castZ K 1 = K.add K.one K.zero := rfl
  rw [e1, e2, e3, h0, hch] at e
  apply h10
  rw [show K.one = K.add K.one K.zero by lib_ring, ← e]
  generalize castZ K a = x; generalize castZ K b = y; lib_ring

end LibCharNZ

#print axioms LibCharNZ.coprime_lt
#print axioms LibCharNZ.castN_ne
