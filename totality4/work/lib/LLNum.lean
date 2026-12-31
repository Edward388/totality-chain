/-
  lib/LLNum.lean — T46 shared library, cycle 695 (G559a): q = 4b + 3 prime, q ≡ 1 (mod 3) ⇒ 3 is a nonresidue mod q, 3^{(q−1)/2} = −1.

    pr_of_prime1   LibZp.Prime1 k ⇒ FTAChain.Pr (k + 1)  (k ≥ 1)
    three_nonsq    ∀ x ∈ ℤ/q, x² ≠ 3      (LibQRAnti.anti_sqB, (3/q)(q/3) = −1)
    three_pow      3^{(q−1)/2} = −1       (LibEulerCrit.euler_nonsquare)
  Lean 4 core only, no axioms.
-/
import lib.LLConv
import lib.QRAnti
import lib.FTABridge

namespace LibLLNum
open DetChain LibRing LibMod LibEulerCrit

theorem pr_of_prime1 (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) : FTAChain.Pr (k + 1) := by
  obtain ⟨j, hj⟩ := LibNatSub.le_ex hk
  refine ⟨⟨j, by rw [hj]; lib_nat⟩, fun d ⟨c, hc⟩ => hp d ⟨c, by rw [hc, Nat.mul_comm]⟩⟩

variable (b : Nat)

/-- q = 4b + 3 = k (b+b) + 1. -/
theorem q_eq : k (b + b) + 1 = (b + b + 1) + (b + b + 1) + 1 := by show 2 * (b + b + 1) + 1 = _; rw [Nat.two_mul]

theorem three_val (hb : 1 ≤ b) : (castN (znR (k (b + b))) 3).val = 3 := by
  show md (k (b + b) + 1) (md (k (b + b) + 1) 1 + md (k (b + b) + 1) (md (k (b + b) + 1) 1 + md (k (b + b) + 1) (md (k (b + b) + 1) 1 + md (k (b + b) + 1) 0))) = 3
  have h3 : 3 < k (b + b) + 1 := by
    show 3 < 2 * (b + b + 1) + 1
    obtain ⟨c, rfl⟩ := LibNatSub.le_ex hb
    show 3 < 2 * (1 + c + (1 + c) + 1) + 1
    exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le (by decide : 2 < 6) (by
      show 6 ≤ 2 * (1 + c + (1 + c) + 1); rw [show 1 + c + (1 + c) + 1 = 3 + (c + c) by lib_nat, Nat.mul_add]; exact Nat.le_add_right _ _))
  have hpos := pos (k (b + b))
  rw [md_of_lt hpos (Nat.lt_trans (by decide : 0 < 3) h3), md_of_lt hpos (Nat.lt_trans (by decide : 1 < 3) h3)]
  rw [md_of_lt hpos (Nat.lt_trans (by decide : 1 < 3) h3), md_of_lt hpos (Nat.lt_trans (by decide : 2 < 3) h3), md_of_lt hpos h3]

/-- **3 is a nonresidue mod q.** -/
theorem three_nonsq (hb : 1 ≤ b) (hp : LibZp.Prime1 (k (b + b))) (h3 : FTAChain.rem 3 (k (b + b) + 1) = 1) :
    ∀ x : ZN (k (b + b)), (znR (k (b + b))).mul x x ≠ castN (znR (k (b + b))) 3 := by
  intro x hx
  have hv := congrArg Subtype.val hx
  rw [three_val b hb] at hv
  change md (k (b + b) + 1) (x.val * x.val) = 3 at hv
  generalize x.val = v at hv
  have hPq : FTAChain.Pr ((b + b + 1) + (b + b + 1) + 1) := by
    rw [← q_eq]; exact pr_of_prime1 _ (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hP3 : FTAChain.Pr ((0 + 0 + 1) + (0 + 0 + 1) + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne : 0 + 0 + 1 ≠ b + b + 1 := by
    intro e
    have : b + b = 0 := Nat.succ.inj e.symm
    obtain ⟨c, rfl⟩ := LibNatSub.le_ex hb
    exact Nat.noConfusion (show Nat.succ (c + (1 + c)) = 0 by rw [← this]; lib_nat)
  have iff := LibQRAnti.anti_sqB 0 b hP3 hPq hne
  have hsq : LibQRAnti.Sq ((b + b + 1) + (b + b + 1) + 1) ((0 + 0 + 1) + (0 + 0 + 1) + 1) := by
    refine ⟨v, ?_⟩
    rw [← q_eq, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, hv]
    exact (md_of_lt (pos (k (b + b))) (by rw [← hv]; exact md_lt (pos _) _)).symm
  have := iff.mp hsq
  rw [← q_eq, h3] at this
  exact Bool.noConfusion this

/-- **3^{(q−1)/2} = −1.** -/
theorem three_pow (hb : 1 ≤ b) (hp : LibZp.Prime1 (k (b + b))) (h3 : FTAChain.rem 3 (k (b + b) + 1) = 1) :
    pw (znR (k (b + b))) (castN (znR (k (b + b))) 3) (b + b + 1) = (znR (k (b + b))).neg (znR (k (b + b))).one := by
  apply euler_nonsquare (b + b) hp _ ?_ (three_nonsq b hb hp h3)
  intro e
  have := congrArg Subtype.val e
  rw [three_val b hb] at this
  exact Nat.noConfusion this

end LibLLNum

#print axioms LibLLNum.three_nonsq
#print axioms LibLLNum.three_pow

#print axioms LibLLNum.pr_of_prime1
#print axioms LibLLNum.q_eq
#print axioms LibLLNum.three_val
