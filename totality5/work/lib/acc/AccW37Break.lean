/-
  lib/acc/AccW37Break.lean — T46 shared library, P vs NP cell 5' (round 273, wall W37 operation step 1): **where
  Smolensky's method breaks for the composite modulus 6**, each step as a Lean statement.
  (B1) Z_6 has zero divisors: 2·3 ≡ 0 with 2, 3 ≢ 0 (zdiv6) — the Euclid step behind p ∣ C(p, i) (AccLucasP.chp_dvd)
       and the field inverse fail.
  (B2) No Fermat gate: for every k ≥ 1, 2^k mod 6 ∈ {2, 4} (pow2_mod6), so no power s^k turns a MOD 6 count into a
       0/1 indicator (nofermat6) — the gate step AccFpGate.ind_p has no analogue.
  (B3) No parity split: 2·h ≢ 1 (mod 6) for all h (nohalf6) — AccSplitP needs 2 invertible.
  (B4) No roots of unity of order coprime to 6: w^5 ≡ 1 or w^7 ≡ 1 (mod 6), w < 6, forces w = 1 (noroot5, noroot7) —
       the target change of AccModqLower cannot run inside Z_6.
  (B5) CRT coupling is exact on values: if x ≡ a (mod 2) and x ≡ b (mod 3) then x ≡ 3a + 4b (mod 6) (crt6) — the
       two prime approximations can be glued value-wise; what fails is degree (OR has symmetric degree O(√n) mod 6,
       AccBBRSym.bbr_and) and the error sets of the two primes add.
    zdiv6, pow2_mod6, nofermat6, two_ne_odd, nohalf6, noroot5, noroot7, md2_6, md3_6, crt6_small, crt6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN

namespace LibAccW37Break
open LibMod

/-- **(B1) zero divisors in Z_6.** -/
theorem zdiv6 : md 6 (2 * 3) = 0 ∧ md 6 2 ≠ 0 ∧ md 6 3 ≠ 0 := ⟨by decide, by decide, by decide⟩

theorem pow2_mod6 : ∀ k, md 6 (2 ^ (k + 1)) = 2 ∨ md 6 (2 ^ (k + 1)) = 4
  | 0 => Or.inl (by decide)
  | k + 1 => by
    have e : md 6 (2 ^ (k + 1 + 1)) = md 6 (md 6 (2 ^ (k + 1)) * 2) := by
      show md 6 (2 ^ (k + 1) * 2) = md 6 (md 6 (2 ^ (k + 1)) * 2)
      exact (md_mul_l (by decide : 0 < 6) _ _).symm
    rw [e]
    match pow2_mod6 k with
    | Or.inl h => rw [h]; exact Or.inr (by decide)
    | Or.inr h => rw [h]; exact Or.inl (by decide)

/-- **(B2) no Fermat gate modulo 6.** -/
theorem nofermat6 (k : Nat) (hk : 1 ≤ k) : md 6 (2 ^ k) ≠ 1 := by
  obtain ⟨j, ej⟩ := Nat.le.dest hk
  have e : k = j + 1 := by rw [← ej]; exact Nat.add_comm 1 j
  rw [e]
  match pow2_mod6 j with
  | Or.inl h => rw [h]; decide
  | Or.inr h => rw [h]; decide

theorem two_ne_odd (a b : Nat) (h : 2 * a = 2 * b + 1) : False := by
  have e1 : md 2 (2 * a) = 0 := by
    rw [show 2 * a = 0 + 2 * a by lib_nat, md_add_mul (by decide : 0 < 2)]; decide
  have e2 : md 2 (2 * b + 1) = 1 := by
    rw [show 2 * b + 1 = 1 + 2 * b by lib_nat, md_add_mul (by decide : 0 < 2)]; decide
  rw [h, e2] at e1
  exact Nat.noConfusion e1

/-- **(B3) 2 is not invertible modulo 6.** -/
theorem nohalf6 (h : Nat) : md 6 (2 * h) ≠ 1 := fun e => by
  have s := spec 6 (2 * h)
  rw [e] at s
  have e2 : 6 * dv 6 (2 * h) + 1 = 2 * (3 * dv 6 (2 * h)) + 1 := by generalize dv 6 (2 * h) = q; lib_nat
  exact two_ne_odd h (3 * dv 6 (2 * h)) (s.trans e2)

/-- **(B4) no 5th or 7th roots of unity ≠ 1 modulo 6.** -/
theorem noroot5 : ∀ w, w < 6 → (w ^ 5) % 6 = 1 → w = 1
  | 0, _, h => absurd h (by decide)
  | 1, _, _ => rfl
  | 2, _, h => absurd h (by decide)
  | 3, _, h => absurd h (by decide)
  | 4, _, h => absurd h (by decide)
  | 5, _, h => absurd h (by decide)
  | w + 6, hw, _ => absurd hw (Nat.not_lt_of_le (Nat.le_add_left 6 w))

theorem noroot7 : ∀ w, w < 6 → (w ^ 7) % 6 = 1 → w = 1
  | 0, _, h => absurd h (by decide)
  | 1, _, _ => rfl
  | 2, _, h => absurd h (by decide)
  | 3, _, h => absurd h (by decide)
  | 4, _, h => absurd h (by decide)
  | 5, _, h => absurd h (by decide)
  | w + 6, hw, _ => absurd hw (Nat.not_lt_of_le (Nat.le_add_left 6 w))

theorem md2_6 (y : Nat) : md 2 y = md 2 (md 6 y) := by
  have s := spec 6 y
  generalize dv 6 y = q at s
  generalize md 6 y = r at s ⊢
  rw [s, show 6 * q + r = r + 2 * (3 * q) by lib_nat, md_add_mul (by decide : 0 < 2)]

theorem md3_6 (y : Nat) : md 3 y = md 3 (md 6 y) := by
  have s := spec 6 y
  generalize dv 6 y = q at s
  generalize md 6 y = r at s ⊢
  rw [s, show 6 * q + r = r + 3 * (2 * q) by lib_nat, md_add_mul (by decide : 0 < 3)]

theorem crt6_small : ∀ u, u < 6 → ∀ v, v < 6 → md 2 u = md 2 v → md 3 u = md 3 v → u = v := by decide

/-- **(B5) CRT gluing of the two prime parts.** -/
theorem crt6 (x a b : Nat) (ha : md 2 x = md 2 a) (hb : md 3 x = md 3 b) : md 6 x = md 6 (3 * a + 4 * b) := by
  have h2 : md 2 (3 * a + 4 * b) = md 2 x := by
    rw [ha, show 3 * a + 4 * b = a + 2 * (a + 2 * b) by lib_nat, md_add_mul (by decide : 0 < 2)]
  have h3 : md 3 (3 * a + 4 * b) = md 3 x := by
    rw [hb, show 3 * a + 4 * b = b + 3 * (a + b) by lib_nat, md_add_mul (by decide : 0 < 3)]
  rw [md2_6, md2_6 x] at h2
  rw [md3_6, md3_6 x] at h3
  exact (crt6_small _ (md_lt (by decide) _) _ (md_lt (by decide) _) h2 h3).symm

end LibAccW37Break

#print axioms LibAccW37Break.zdiv6
#print axioms LibAccW37Break.pow2_mod6
#print axioms LibAccW37Break.nofermat6
#print axioms LibAccW37Break.two_ne_odd
#print axioms LibAccW37Break.nohalf6
#print axioms LibAccW37Break.noroot5
#print axioms LibAccW37Break.noroot7
#print axioms LibAccW37Break.md2_6
#print axioms LibAccW37Break.md3_6
#print axioms LibAccW37Break.crt6_small
#print axioms LibAccW37Break.crt6
