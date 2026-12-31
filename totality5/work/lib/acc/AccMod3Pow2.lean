/-
  lib/acc/AccMod3Pow2.lean — T46 shared library, P vs NP cell 5' (round 1633, (c1') for moduli 2, 4, ..., 2^J):
  **Smolensky's lower bound for MOD_3 residues against formulas whose MOD gates have moduli 2^j (j <= J)**. The MOD 2^j
  gates are removed by AccTPp.tPp at p = 2 (prime1_two'), which keeps values (ev_tPp), leaves only MOD 2 gates
  (modPp_tPp), keeps fan-in (fanK_tPp) and multiplies depth by at most 2^J + 3 (dp_tPp); then AccMod3Lower2.mod3_lower2
  gives 2^t <= 4 * (3 * Sz) for Sz bounding the sizes of the converted formulas, whenever
  16 ((t^((2^J+3) h') + 2)^2) <= 3m + 1 (mod3_lower2pw).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod3Lower2
import lib.acc.AccTPpLow
import lib.PrimePow

namespace LibAccMod3Pow2
open Found.Pnp815 LibAccTPp LibAccTPpLow LibAccF3Ap LibAccF3Par LibAccEwAF2 LibAccEwAF3 LibAccFpAp

/-- 2 is prime. -/
theorem prime1_two' : LibZp.Prime1 1 := fun d hd =>
  match d, hd with
  | 0, ⟨c, h⟩ => absurd (h.trans (Nat.zero_mul c)) (by decide)
  | 1, _ => Or.inl rfl
  | 2, _ => Or.inr rfl
  | d + 3, h => absurd (LibPrimePow.le_of_dvd (by decide : 0 < 2) h) (fun h' =>
      Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d)))) h'))))

theorem sq_mono {a b : Nat} (h : a ≤ b) : (a + 1 + 1) * (a + 1 + 1) ≤ (b + 1 + 1) * (b + 1 + 1) :=
  Nat.mul_le_mul (Nat.succ_le_succ (Nat.succ_le_succ h)) (Nat.succ_le_succ (Nat.succ_le_succ h))

/-- **Smolensky for MOD_3 residues against moduli 2, 4, ..., 2^J.** -/
theorem mod3_lower2pw (m K t J h' Sz : Nat) (hJ : J ≤ K) (hK2 : 2 ≤ K) (ht : 1 ≤ t) (F : Nat → AF)
    (hm : ∀ r, r < 3 → ModPpw 1 J (F r)) (hK : ∀ r, r < 3 → FanK K (F r)) (hd : ∀ r, r < 3 → dpA (F r) ≤ h')
    (hs : ∀ r, r < 3 → szA (tPp 1 J (F r)) ≤ Sz)
    (hF : ∀ r, r < 3 → ∀ y, y.length = m + m → evA (asgB y) (F r) = Nat.beq (LibMod.md 3 (LibAccModqTarget.cntB y)) r)
    (hD : 16 * ((t ^ ((2 ^ J + 3) * h') + 1 + 1) * (t ^ ((2 ^ J + 3) * h') + 1 + 1)) ≤ 3 * m + 1) :
    2 ^ t ≤ 4 * (3 * Sz) := by
  have hdep : ∀ r, r < 3 → dpA (tPp 1 J (F r)) ≤ (2 ^ J + 3) * h' := fun r hr =>
    Nat.le_trans (dp_tPp 1 J (F r)) (Nat.mul_le_mul_left _ (hd r hr))
  exact LibAccMod3Lower2.mod3_lower2 m K t ((2 ^ J + 3) * h') Sz ht (fun r => tPp 1 J (F r))
    (fun r _ => modPp_tPp 1 J (F r)) (fun r hr => fanK_tPp 1 J K hJ hK2 (F r) (hK r hr)) hdep hs
    (fun r hr y hy => (ev_tPp 1 prime1_two' J (asgB y) (F r) (hm r hr)).trans (hF r hr y hy)) hD

end LibAccMod3Pow2

#print axioms LibAccMod3Pow2.prime1_two'
#print axioms LibAccMod3Pow2.sq_mono
#print axioms LibAccMod3Pow2.mod3_lower2pw
