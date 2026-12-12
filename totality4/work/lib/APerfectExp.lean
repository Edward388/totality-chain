/-
  lib/APerfectExp.lean — T46 shared library (for agent1/agent2 (even perfect numbers and Mersenne exponents)):
    even_perfect_exp   n even, 0 < n, σ(n) = 2n  ⇒  ∃ a q, a + 2 prime ∧ q prime ∧ q + 1 = 2^(a+2) ∧ n = 2^(a+1) q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AEuclidEuler
import lib.MersExp

namespace LibAPerfectExp
open DetChain LibInt

theorem even_perfect_exp {n : Nat} (hn : 0 < n) (he : 2 ∣ n) (hp : LibDivFun.sig intR 1 n = 2 * (n : Int)) :
    ∃ a q, LibPrimePow.Prime (a + 2) ∧ LibPrimePow.Prime q ∧ q + 1 = 2 ^ (a + 2) ∧ n = 2 ^ (a + 1) * q := by
  obtain ⟨a, q, hq, hq1, hnq⟩ := LibAEuclidEuler.even_perfect_form hn he hp
  exact ⟨a, q, ⟨Nat.succ_lt_succ (Nat.succ_pos a),
    LibMersExp.mers_exp (a + 2) q hq1 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le a))) hq.2⟩, hq, hq1, hnq⟩

end LibAPerfectExp

#print axioms LibAPerfectExp.even_perfect_exp
