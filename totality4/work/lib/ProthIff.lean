/-
  lib/ProthIff.lean — T46 shared library, cycle 721 (G608): Proth's test (equivalence).

    proth_iff   N = c·2^{j+1} + 1, 1 ≤ c < 2^{j+1}:  N prime ⇔ ∃ a, a^{(N−1)/2} ≡ −1 (mod N)
  (→ from existence of a non-residue LibNonRes.nonres_exists, ← from ProthGen.proth_test.)
  Lean 4 core only, no axioms.
-/
import lib.HaarCatalan
import lib.ProthGen
import lib.NonRes

namespace LibProthIff
open DetChain LibRing LibMod LibEulerCrit

theorem proth_iff (j c N' : Nat) (hN : N' = c * 2 ^ (j + 1)) (hc : c < 2 ^ (j + 1)) (hc1 : 1 ≤ c) :
    (∀ d, d ∣ N' + 1 → d = 1 ∨ d = N' + 1) ↔
      ∃ a, pw (znR N') (mk N' a) (c * 2 ^ j) = (znR N').neg (znR N').one := by
  constructor
  · intro hp
    have hpos : 1 ≤ c * 2 ^ j := Nat.le_trans hc1 (Nat.le_mul_of_pos_right c (LibProth.pow2_pos j))
    obtain ⟨m, hm⟩ := LibNatSub.le_ex hpos
    have hNk : N' = k m := by
      rw [hN]; show c * 2 ^ (j + 1) = 2 * (m + 1)
      rw [Nat.pow_succ, show m + 1 = c * 2 ^ j by rw [hm, Nat.add_comm]]
      generalize 2 ^ j = t; lib_nat
    subst hNk
    obtain ⟨n, _, hn⟩ := LibNonRes.nonres_exists m hp
    refine ⟨n.val, ?_⟩
    rw [mk_val, show c * 2 ^ j = m + 1 by rw [hm, Nat.add_comm]]
    exact hn
  · intro ⟨a, ha⟩
    exact LibProthGen.proth_test j c N' a hN hc ha

end LibProthIff

#print axioms LibProthIff.proth_iff
