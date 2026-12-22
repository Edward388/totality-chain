/-
  lib/acc/AccModq73.lean — T46 shared library, P vs NP cell 5' (round 272, wall W37 attack (a)): the concrete instance
  p = 7, q = 3 of AccModqLower: 7 is prime (prime1_six), ω = 2 is a cube root of unity modulo 7 (2³ = 8 ≡ 1, 2·4 ≡ 1,
  (2 − 1)·1 ≡ 1), so formulas with only MOD 7 gates, depth ≤ h' and size ≤ Sz that compute the three residue indicators
  [|y| ≡ r (mod 3)] on 2m bits satisfy 7^t ≤ 12·Sz whenever 16((6t)^h' + 2)² ≤ 3m + 1 (modq73).
    prime1_six, modq73
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModqLower
import lib.PrimePow

namespace LibAccModq73
open Found.Pnp815 LibMod LibAccF3Deg LibAccFpDeg LibAccFpAp LibAccEwAF2 LibAccEwAF3 LibAccModqTarget LibAccModqLower

theorem prime1_six : LibZp.Prime1 6 := fun d hd =>
  match d, hd with
  | 0, ⟨c, h⟩ => absurd (h.trans (Nat.zero_mul c)) (by decide)
  | 1, _ => Or.inl rfl
  | 2, h => absurd (md_zero_of_dvd (by decide : 0 < 2) h) (by decide)
  | 3, h => absurd (md_zero_of_dvd (by decide : 0 < 3) h) (by decide)
  | 4, h => absurd (md_zero_of_dvd (by decide : 0 < 4) h) (by decide)
  | 5, h => absurd (md_zero_of_dvd (by decide : 0 < 5) h) (by decide)
  | 6, h => absurd (md_zero_of_dvd (by decide : 0 < 6) h) (by decide)
  | 7, _ => Or.inr rfl
  | d + 8, h => absurd (LibPrimePow.le_of_dvd (by decide : 0 < 7) h) (fun h' =>
      Nat.not_succ_le_self 7 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 7 d)) h'))

/-- **MOD 3 residues need size ≥ 7^t / 12 for formulas with only MOD 7 gates.** -/
theorem modq73 (m K t h' Sz : Nat) (ht : 1 ≤ t) (F : Nat → AF)
    (hm : ∀ r, ModPp 7 (F r)) (hK : ∀ r, FanK K (F r)) (hd : ∀ r, dpA (F r) ≤ h') (hs : ∀ r, szA (F r) ≤ Sz)
    (hF : ∀ r y, y.length = m + m → evA (asgB y) (F r) = Nat.beq (md 3 (cntB y)) r)
    (hD : 16 * (((t * 6) ^ h' + 1 + 1) * ((t * 6) ^ h' + 1 + 1)) ≤ 3 * m + 1) :
    7 ^ t ≤ 4 * (3 * Sz) :=
  modq_lower 6 (by decide) prime1_six 4 rfl 2 4 1 3 (by decide)
    ⟨1, by show (8 : Int) - 1 = (2 * 4 - 1) * 1; rfl⟩ ⟨1, by show (2 : Int) * 4 - 1 = (2 * 4 - 1) * 1; rfl⟩
    ⟨0, by show ((2 : Int) - 1) * 1 - 1 = (2 * 4 - 1) * 0; rfl⟩ m K t h' Sz ht F hm hK hd hs hF hD

end LibAccModq73

#print axioms LibAccModq73.prime1_six
#print axioms LibAccModq73.modq73
