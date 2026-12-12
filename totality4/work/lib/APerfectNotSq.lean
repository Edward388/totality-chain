/-
  lib/APerfectNotSq.lean — T46 shared library (for agent1/agent2 (perfect numbers are not 2^a · odd square)):
    sig_2a_sq_odd      m odd, 0 < m:  σ_(k+1)(2^a m²) is odd
    perfect_not_2a_sq  m odd, 0 < m:  σ(2^a m²) ≠ 2 · 2^a m²   (no perfect number is a square or twice a square)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfectSq

namespace LibAPerfectNotSq
open DetChain LibInt LibARSPos LibADconvGe

theorem sig_2a_sq_odd (k a : Nat) {m : Nat} (hm : 0 < m) (hodd : ¬ 2 ∣ m) :
    ∃ Z, NN Z ∧ LibDivFun.sig intR (k + 1) (2 ^ a * (m * m)) = 1 + 2 * Z := by
  have hmm : ¬ 2 ∣ m * m := fun h => by
    cases LibGcd.euclid_prime LibMultUnique.prime2.2 h with
    | inl h' => exact hodd h'
    | inr h' => exact hodd h'
  rw [LibASigmaHecke.sig_mul_cop (k + 1) (LibMobiusPow.pw_pos (Nat.zero_lt_succ 1) a) (Nat.mul_pos hm hm)
    (LibPrimePow.cop_pow LibMultUnique.prime2 hmm a)]
  obtain ⟨Z1, hZ1, e1⟩ := LibASigmaParity.sig_two_pp k a
  obtain ⟨Z2, hZ2, e2⟩ := LibAOddPerfectSq.sig_sq_odd (k + 1) m m (Nat.le_refl m) hm hodd
  rw [e1, e2]; exact LibAOddPerfectSq.odd_mul hZ1 hZ2

/-- **No perfect number has the form 2^a · m² with m odd.** -/
theorem perfect_not_2a_sq (a : Nat) {m : Nat} (hm : 0 < m) (hodd : ¬ 2 ∣ m) :
    LibDivFun.sig intR 1 (2 ^ a * (m * m)) ≠ 2 * ((2 ^ a * (m * m) : Nat) : Int) := fun h => by
  obtain ⟨Z, ⟨N, hN⟩, e⟩ := sig_2a_sq_odd 0 a hm hodd
  rw [h, hN] at e
  have e2 : ((2 * N + 1 : Nat) : Int) = ((2 * (2 ^ a * (m * m)) : Nat) : Int) := by
    show 2 * (N : Int) + 1 = 2 * ((2 ^ a * (m * m) : Nat) : Int)
    rw [e]; generalize (N : Int) = X; lib_int
  exact LibAPerfect.odd_ne_even N _ (Int.ofNat.inj e2)

end LibAPerfectNotSq

#print axioms LibAPerfectNotSq.sig_2a_sq_odd
#print axioms LibAPerfectNotSq.perfect_not_2a_sq
